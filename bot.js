// Morpho Blue liquidation bot for Base.
// Finds borrowers via the Morpho API, checks health on-chain every few seconds,
// and liquidates through the MorphoLiquidator contract (no capital needed).
import { ethers } from "ethers";
import http from "node:http";
import fs from "node:fs";

// ---------- config ----------
const env = (k, d) => process.env[k] ?? d;
const RPC_URL = env("RPC_URL");
const PRIVATE_KEY = env("PRIVATE_KEY");
const LIQUIDATOR = env("LIQUIDATOR");
const DRY_RUN = env("DRY_RUN", "true") !== "false";          // simulate only until you set DRY_RUN=false
const CHECK_SEC = Number(env("CHECK_SEC", 6));                 // on-chain health check interval
const BORROWERS_REFRESH_MIN = Number(env("BORROWERS_REFRESH_MIN", 10));
const MARKETS_REFRESH_MIN = Number(env("MARKETS_REFRESH_MIN", 60));
const MIN_MARKET_BORROW_USD = Number(env("MIN_MARKET_BORROW_USD", 10000));
const MIN_PROFIT_BPS = Number(env("MIN_PROFIT_BPS", 30));      // of repaid amount, after swap slippage
const SLIPPAGE_BPS = Number(env("SLIPPAGE_BPS", 50));
const PRIORITY_GWEI = env("PRIORITY_GWEI", "0.01");
const PORT = Number(env("PORT", 10000));
const FULL_SCAN_SEC = Number(env("FULL_SCAN_SEC", 300));     // full scan of all borrowers
const HOT_PCT = Number(env("HOT_PCT", 95));                  // LTV at >= this % of LLTV gets checked every CHECK_SEC
const hot = new Set();
const hotInfo = new Map();   // key -> { pair, borrower, ratio, debtUsd }
const MIN_DEBT_USD = Number(env("MIN_DEBT_USD", 50));         // ignore positions smaller than this
const USDC = "0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913";
const usdCache = new Map();                                     // token -> { usd, at }
let noDebt = new Set();
let noDebtSince = Date.now();
if (!RPC_URL || !PRIVATE_KEY || !LIQUIDATOR) { console.error("Set RPC_URL, PRIVATE_KEY and LIQUIDATOR"); process.exit(1); }

const CHAIN_ID = 8453;
const MORPHO = "0xBBBBBbbBBb9cC5e90e3b3Af64bdAF62C37EEFFCb";
const MULTICALL3 = "0xcA11bde05977b3631167028862bE2a173976CA11";
const WETH = "0x4200000000000000000000000000000000000006";
const MORPHO_API = "https://api.morpho.org/graphql";
const KYBER = "https://aggregator-api.kyberswap.com/base/api/v1";
const KYBER_CLIENT = "jedi-liq-bot";
const WAD = 10n ** 18n;
const ORACLE_SCALE = 10n ** 36n;

const provider = new ethers.JsonRpcProvider(RPC_URL, CHAIN_ID, { staticNetwork: true });
const wallet = new ethers.Wallet(PRIVATE_KEY, provider);

const morphoI = new ethers.Interface([
  "function idToMarketParams(bytes32) view returns (address loanToken, address collateralToken, address oracle, address irm, uint256 lltv)",
  "function market(bytes32) view returns (uint128 totalSupplyAssets, uint128 totalSupplyShares, uint128 totalBorrowAssets, uint128 totalBorrowShares, uint128 lastUpdate, uint128 fee)",
  "function position(bytes32, address) view returns (uint256 supplyShares, uint128 borrowShares, uint128 collateral)",
]);
const oracleI = new ethers.Interface(["function price() view returns (uint256)"]);
const erc20I = new ethers.Interface(["function decimals() view returns (uint8)", "function symbol() view returns (string)"]);
const multicall = new ethers.Contract(MULTICALL3, [
  "function aggregate3((address target, bool allowFailure, bytes callData)[] calls) view returns ((bool success, bytes returnData)[])",
], provider);
const liquidator = new ethers.Contract(LIQUIDATOR, [
  "function liquidate((address loanToken, address collateralToken, address oracle, address irm, uint256 lltv) mp, address borrower, uint256 seizedAssets, uint256 repaidShares, address router, uint256 amountIn, bytes swapCall)",
], wallet);

// ---------- state ----------
let markets = new Map();       // id -> { params, borrowers: Set }
const tokens = new Map();      // address -> { symbol, decimals }
const cooldown = new Map();
const ignoreMarket = new Map(); // id -> mute until timestamp    // id:borrower -> timestamp
const stats = { started: new Date().toISOString(), checks: 0, candidates: 0, sent: 0, lastCheck: null, lastError: null, recent: [] };

const now = () => new Date().toISOString();
const log = (...a) => console.log(now(), ...a);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const note = (msg) => { log(msg); stats.recent.unshift(`${now()} ${msg}`); stats.recent.length = Math.min(stats.recent.length, 30); };

// ---------- helpers ----------
async function batch(calls, label) {
  const CHUNK = 200, PAR = Number(env("PARALLEL", 4));
  const chunks = [];
  for (let i = 0; i < calls.length; i += CHUNK) chunks.push(calls.slice(i, i + CHUNK));
  const out = new Array(chunks.length);
  let next = 0, done = 0;
  const t0 = Date.now();
  const worker = async () => {
    while (next < chunks.length) {
      const k = next++;
      out[k] = await Promise.race([
        multicall.aggregate3(chunks[k].map((c) => ({ target: c.target, allowFailure: true, callData: c.data }))),
        new Promise((_, rej) => setTimeout(() => rej(new Error("multicall timed out after 30s")), 30000)),
      ]);
      done++;
      if (label && (done % 50 === 0 || done === chunks.length)) log(`  ${label}: ${done}/${chunks.length} batches (${((Date.now() - t0) / 1000).toFixed(0)}s)`);
    }
  };
  await Promise.all(Array.from({ length: Math.min(PAR, chunks.length) }, worker));
  return out.flat();
}

async function gql(query, variables) {
  const r = await fetch(MORPHO_API, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ query, variables }) });
  const j = await r.json();
  if (j.errors?.length) throw new Error("Morpho API: " + j.errors.map((e) => e.message).join("; "));
  return j.data;
}

async function tokenInfo(addr) {
  const k = addr.toLowerCase();
  if (tokens.has(k)) return tokens.get(k);
  const [d, s] = await batch([{ target: addr, data: erc20I.encodeFunctionData("decimals") }, { target: addr, data: erc20I.encodeFunctionData("symbol") }]);
  const info = {
    decimals: d.success ? Number(erc20I.decodeFunctionResult("decimals", d.returnData)[0]) : 18,
    symbol: s.success ? (() => { try { return erc20I.decodeFunctionResult("symbol", s.returnData)[0]; } catch { return addr.slice(0, 8); } })() : addr.slice(0, 8),
  };
  tokens.set(k, info);
  return info;
}

const fmt = (amt, dec) => Number(ethers.formatUnits(amt, dec)).toLocaleString("en-US", { maximumFractionDigits: 4 });
const lif = (lltv) => { const v = (WAD * WAD) / ((3n * lltv) / 10n + (7n * WAD) / 10n); const max = (115n * WAD) / 100n; return v < max ? v : max; };
const toAssetsUp = (shares, totalAssets, totalShares) => (shares * (totalAssets + 1n) + (totalShares + 1000000n) - 1n) / (totalShares + 1000000n);

// ---------- discovery ----------
async function refreshMarkets() {
  const ids = [];
  for (let skip = 0; ; skip += 500) {
    const d = await gql(`query($skip:Int){ markets(first:500, skip:$skip, where:{chainId_in:[${CHAIN_ID}]}) { items { marketId state { borrowAssetsUsd } } } }`, { skip });
    const items = d.markets.items;
    for (const m of items) if ((m.state?.borrowAssetsUsd ?? 0) >= MIN_MARKET_BORROW_USD) ids.push(m.marketId);
    if (items.length < 500) break;
  }
  const res = await batch(ids.map((id) => ({ target: MORPHO, data: morphoI.encodeFunctionData("idToMarketParams", [id]) })));
  const next = new Map();
  ids.forEach((id, i) => {
    if (!res[i].success) return;
    const p = morphoI.decodeFunctionResult("idToMarketParams", res[i].returnData);
    if (p.collateralToken === ethers.ZeroAddress || p.oracle === ethers.ZeroAddress) return;
    next.set(id, { params: { loanToken: p.loanToken, collateralToken: p.collateralToken, oracle: p.oracle, irm: p.irm, lltv: p.lltv }, borrowers: markets.get(id)?.borrowers ?? new Set() });
  });
  markets = next;
  log(`Markets: tracking ${markets.size} Base markets with >= $${MIN_MARKET_BORROW_USD.toLocaleString()} borrowed`);
}

let posFilter = null;
async function positionsQuery(keys, skip = 0) {
  const tries = posFilter ? [posFilter] : ["marketId_in", "marketUniqueKey_in"];
  let lastErr;
  for (const f of tries) {
    try {
      const d = await gql(`query($keys:[String!], $skip:Int){ marketPositions(first:1000, skip:$skip, orderBy:BorrowShares, orderDirection:Desc, where:{chainId_in:[${CHAIN_ID}], ${f}:$keys}) { items { user { address } market { marketId } } } }`, { keys, skip });
      if (!posFilter) { posFilter = f; log(`Morpho API positions filter: ${f}`); }
      return d;
    } catch (e) { lastErr = e; }
  }
  throw lastErr;
}

async function refreshBorrowers() {
  if (Date.now() - noDebtSince > 3600e3) { noDebt = new Set(); noDebtSince = Date.now(); }
  const ids = [...markets.keys()];
  let total = 0;
  for (let i = 0; i < ids.length; i++) {
    const keys = ids.slice(i, i + 1);
    for (let skip = 0; skip < 20000; skip += 1000) {
      let d;
      try { d = await positionsQuery(keys, skip); } catch (e) { if (skip === 0) throw e; log(`  paging stopped at ${skip} for market ${keys[0].slice(0, 10)}`); break; }
      const items = d.marketPositions.items;
      for (const p of items) {
        const m = markets.get(p.market.marketId);
        if (m && !noDebt.has(p.market.marketId + ":" + p.user.address)) m.borrowers.add(p.user.address);
      }
      if (items.length < 1000) break;
    }
  }
  for (const m of markets.values()) total += m.borrowers.size;
  log(`Borrowers: watching ${total} positions`);
}

// ---------- health check ----------
async function usdPrice(token) {
  const k = token.toLowerCase();
  const info = await tokenInfo(token);
  if (k === USDC.toLowerCase()) return 1;
  const c = usdCache.get(k);
  if (c && Date.now() - c.at < 3600e3) return c.usd;
  let usd = null;
  try {
    const r = await kyberRoute(token, USDC, 10n ** BigInt(info.decimals));
    if (r) usd = Number(r.amountOut) / 1e6;
  } catch {}
  usdCache.set(k, { usd, at: Date.now() });
  return usd;
}

const debtUsd = (amount, token) => {
  const c = usdCache.get(token.toLowerCase()), info = tokens.get(token.toLowerCase());
  const usd = token.toLowerCase() === USDC.toLowerCase() ? 1 : c?.usd;
  if (usd == null || !info) return null;
  return Number(ethers.formatUnits(amount, info.decimals)) * usd;
};

async function check(full) {
  const ids = [...markets.keys()];
  if (full) for (const id of ids) { await usdPrice(markets.get(id).params.loanToken); await tokenInfo(markets.get(id).params.collateralToken); }
  const calls = [];
  const map = [];
  for (const id of ids) {
    const m = markets.get(id);
    const list = full ? [...m.borrowers] : [...m.borrowers].filter((b) => hot.has(id + ":" + b));
    if (!list.length) continue;
    calls.push({ target: MORPHO, data: morphoI.encodeFunctionData("market", [id]) }); map.push({ kind: "market", id });
    calls.push({ target: m.params.oracle, data: oracleI.encodeFunctionData("price") }); map.push({ kind: "price", id });
    for (const b of list) { calls.push({ target: MORPHO, data: morphoI.encodeFunctionData("position", [id, b]) }); map.push({ kind: "pos", id, b }); }
  }
  if (!calls.length) { stats.checks++; stats.lastCheck = now(); return; }
  const res = await batch(calls, full ? "full scan" : null);
  const mk = {}, px = {};
  const candidates = [];
  let dropped = 0;
  res.forEach((r, i) => {
    const t = map[i];
    if (!r.success) return;
    if (t.kind === "market") mk[t.id] = morphoI.decodeFunctionResult("market", r.returnData);
    else if (t.kind === "price") px[t.id] = oracleI.decodeFunctionResult("price", r.returnData)[0];
    else {
      const p = morphoI.decodeFunctionResult("position", r.returnData);
      const m = mk[t.id], price = px[t.id];
      const mkt = markets.get(t.id);
      if (!mkt) return;
      const k = t.id + ":" + t.b;
      if (p.borrowShares === 0n) { if (full) { mkt.borrowers.delete(t.b); noDebt.add(k); hot.delete(k); hotInfo.delete(k); dropped++; } return; }
      if (!m || !price) return;
      const borrow = toAssetsUp(p.borrowShares, m.totalBorrowAssets, m.totalBorrowShares);
      const usd = debtUsd(borrow, mkt.params.loanToken);
      if (full && usd != null && usd < MIN_DEBT_USD) { mkt.borrowers.delete(t.b); noDebt.add(k); hot.delete(k); hotInfo.delete(k); dropped++; return; }
      const maxBorrow = (((p.collateral * price) / ORACLE_SCALE) * mkt.params.lltv) / WAD;
      if (maxBorrow > 0n && borrow * 100n >= maxBorrow * BigInt(HOT_PCT)) {
        hot.add(k);
        const sym = (a) => tokens.get(a.toLowerCase())?.symbol ?? "?";
        hotInfo.set(k, { pair: sym(mkt.params.collateralToken) + "/" + sym(mkt.params.loanToken), borrower: t.b, ratio: Number((borrow * 1000000n) / maxBorrow) / 10000, debtUsd: usd });
      } else { hot.delete(k); hotInfo.delete(k); }
      if (borrow > maxBorrow) candidates.push({ id: t.id, borrower: t.b, borrowShares: p.borrowShares, collateral: p.collateral, borrow, price, usd });
    }
  });
  stats.checks++; stats.lastCheck = now(); stats.hot = hot.size;
  if (full) stats.lastFull = now();
  if (full) { let n = 0; for (const m of markets.values()) n += m.borrowers.size; stats.positions = n; log(`Full scan done: ${n} positions >= $${MIN_DEBT_USD} debt (dropped ${dropped} empty/dust), ${hot.size} within ${100 - HOT_PCT}% of liquidation`); }
  for (const c of candidates) await tryLiquidate(c).catch((e) => note(`error on ${c.borrower.slice(0, 10)}: ${e.shortMessage || e.message}`));
}

// ---------- execution ----------
async function kyberRoute(tokenIn, tokenOut, amountIn) {
  const r = await fetch(`${KYBER}/routes?tokenIn=${tokenIn}&tokenOut=${tokenOut}&amountIn=${amountIn}`, { headers: { "x-client-id": KYBER_CLIENT } });
  const j = await r.json();
  return j.code === 0 && j.data?.routeSummary ? j.data.routeSummary : null;
}

async function kyberBuild(routeSummary) {
  const r = await fetch(`${KYBER}/route/build`, {
    method: "POST", headers: { "content-type": "application/json", "x-client-id": KYBER_CLIENT },
    body: JSON.stringify({ routeSummary, sender: LIQUIDATOR, recipient: LIQUIDATOR, slippageTolerance: SLIPPAGE_BPS }),
  });
  const j = await r.json();
  return j.code === 0 && j.data?.data ? j.data : null;
}

function skipFor(c, mins, msg, muteMarket) {
  cooldown.set(`${c.id}:${c.borrower}`, Date.now() + mins * 60e3);
  if (muteMarket) ignoreMarket.set(c.id, Date.now() + 6 * 3600e3);
  note(msg);
}

// Size a liquidation: full if collateral covers it, otherwise seize all collateral; scaled by frac (bps)
function sizeIt(c, L, frac) {
  const f = BigInt(frac);
  const seizeFull = (((c.borrow * L) / WAD) * ORACLE_SCALE) / c.price;
  if ((seizeFull * 1001n) / 1000n < c.collateral) {
    return { seizedArg: 0n, sharesArg: (c.borrowShares * f) / 10000n, swapIn: (((seizeFull * f) / 10000n) * 9995n) / 10000n, repaidEst: (((c.borrow * f) / 10000n) * 10001n) / 10000n };
  }
  const seized = (c.collateral * f) / 10000n;
  return { seizedArg: seized, sharesArg: 0n, swapIn: seized, repaidEst: (((seized * c.price + ORACLE_SCALE - 1n) / ORACLE_SCALE) * WAD + L - 1n) / L };
}

async function tryLiquidate(c) {
  const key = `${c.id}:${c.borrower}`;
  if ((cooldown.get(key) || 0) > Date.now() || (ignoreMarket.get(c.id) || 0) > Date.now()) return;
  cooldown.set(key, Date.now() + 60_000);
  stats.candidates++;

  const mp = markets.get(c.id).params;
  const L = lif(mp.lltv);
  const loan = await tokenInfo(mp.loanToken), coll = await tokenInfo(mp.collateralToken);
  const who = `${coll.symbol}/${loan.symbol} ${c.borrower.slice(0, 10)}`;

  // Try full size first; if slippage kills it, try smaller partial liquidations
  let pick = null, first = null;
  for (const frac of [10000, 5000, 2000, 500]) {
    const sz = sizeIt(c, L, frac);
    if (sz.swapIn === 0n || sz.repaidEst === 0n) break;
    const route = await kyberRoute(mp.collateralToken, mp.loanToken, sz.swapIn);
    if (!route) { if (frac === 10000) return skipFor(c, 60, `skip ${who}: no swap route (retry in 1h)`, false); continue; }
    const outMin = (BigInt(route.amountOut) * BigInt(10000 - SLIPPAGE_BPS)) / 10000n;
    const profit = outMin - sz.repaidEst;
    const cur = { ...sz, frac, route, profit };
    if (!first) first = cur;
    if (profit >= (sz.repaidEst * BigInt(MIN_PROFIT_BPS)) / 10000n) { pick = cur; break; }
    if (profit < -(sz.repaidEst / 2n)) break; // deeply negative: smaller size won't fix a broken price
  }

  const usd = c.usd ?? debtUsd(c.borrow, mp.loanToken);
  if (!pick) {
    const broken = first && first.profit < -(first.repaidEst / 2n) && (usd ?? 0) >= MIN_DEBT_USD;
    const d = first ? `repay ~${fmt(first.repaidEst, loan.decimals)} ${loan.symbol}, est profit ${fmt(first.profit, loan.decimals)}` : "";
    return skipFor(c, 15, `skip ${who} ${d} (unprofitable at all sizes)${broken ? " - broken price, market muted 6h" : ""}`, broken);
  }

  const desc = `${who} ${pick.frac / 100}% repay ~${fmt(pick.repaidEst, loan.decimals)} ${loan.symbol}, est profit ${fmt(pick.profit, loan.decimals)} ${loan.symbol}`;

  // Profit must beat gas
  const pUsd = debtUsd(pick.profit, mp.loanToken);
  const fee = await provider.getFeeData();
  const gasEth = Number(ethers.formatEther(1_500_000n * (fee.maxFeePerGas ?? fee.gasPrice ?? 0n)));
  const ethUsd = await usdPrice(WETH);
  if (pUsd != null && ethUsd != null && pUsd < gasEth * ethUsd * 2) return skipFor(c, 15, `skip ${desc} (profit below gas)`, false);

  const built = await kyberBuild(pick.route);
  if (!built) return note(`skip ${desc}: route build failed`);
  const args = [mp, c.borrower, pick.seizedArg, pick.sharesArg, built.routerAddress, pick.swapIn, built.data];

  await liquidator.liquidate.staticCall(...args);      // throws if it would fail
  const gas = await liquidator.liquidate.estimateGas(...args);

  if (DRY_RUN) return note(`DRY RUN would liquidate ${desc} (gas ${gas})`);

  const tx = await liquidator.liquidate(...args, { gasLimit: (gas * 13n) / 10n, maxPriorityFeePerGas: ethers.parseUnits(PRIORITY_GWEI, "gwei") });
  stats.sent++;
  note(`SENT ${desc} tx ${tx.hash}`);
  const rc = await tx.wait();
  if (rc.status === 1) stats.success = (stats.success || 0) + 1;
  note(`${rc.status === 1 ? "SUCCESS" : "REVERTED"} ${tx.hash}`);
}

const balI = new ethers.Interface(["function balanceOf(address) view returns (uint256)"]);
async function refreshBalances() {
  try {
    stats.gasEth = Number(ethers.formatEther(await provider.getBalance(wallet.address)));
    const toks = [...new Set([...markets.values()].flatMap((m) => [m.params.loanToken, m.params.collateralToken]).map((a) => a.toLowerCase()))];
    const res = await batch(toks.map((t) => ({ target: t, data: balI.encodeFunctionData("balanceOf", [LIQUIDATOR]) })));
    const out = [];
    for (let i = 0; i < toks.length; i++) {
      if (!res[i].success) continue;
      const raw = balI.decodeFunctionResult("balanceOf", res[i].returnData)[0];
      if (raw === 0n) continue;
      const info = await tokenInfo(toks[i]);
      const usd = await usdPrice(toks[i]);
      const amount = Number(ethers.formatUnits(raw, info.decimals));
      out.push({ symbol: info.symbol, amount, usd: usd == null ? null : amount * usd });
    }
    stats.balances = out;
  } catch (e) { log("balance refresh failed:", e.shortMessage || e.message); }
}

// ---------- status server (Render) ----------
const DASH = new URL("./dashboard.html", import.meta.url);
http.createServer((req, res) => {
  if (req.url.startsWith("/api/status")) {
    const hotList = [...hotInfo.values()].sort((a, b) => b.ratio - a.ratio).slice(0, 25);
    res.writeHead(200, { "content-type": "application/json", "cache-control": "no-store" });
    return res.end(JSON.stringify({ dryRun: DRY_RUN, wallet: wallet.address, liquidator: LIQUIDATOR, markets: markets.size, checkSec: CHECK_SEC, ...stats, hotList }));
  }
  try {
    res.writeHead(200, { "content-type": "text/html; charset=utf-8" });
    res.end(fs.readFileSync(DASH));
  } catch { res.writeHead(500); res.end("dashboard.html missing next to bot.js"); }
}).listen(PORT, () => log(`Dashboard on http://localhost:${PORT}`));

// ---------- main loop ----------
// Hot positions are checked every CHECK_SEC; market/borrower refresh and full scans run in the background.
async function main() {
  log(`Morpho liquidation bot on Base | wallet ${wallet.address} | contract ${LIQUIDATOR} | ${DRY_RUN ? "DRY RUN" : "LIVE"}`);
  let lastMarkets = 0, lastBorrowers = 0, lastFull = 0, bgBusy = false, lastBal = 0;
  for (;;) {
    if (!bgBusy && (Date.now() - lastMarkets > MARKETS_REFRESH_MIN * 60e3 || Date.now() - lastBorrowers > BORROWERS_REFRESH_MIN * 60e3 || Date.now() - lastFull > FULL_SCAN_SEC * 1000)) {
      bgBusy = true;
      (async () => {
        try {
          if (Date.now() - lastMarkets > MARKETS_REFRESH_MIN * 60e3) { await refreshMarkets(); lastMarkets = Date.now(); lastBorrowers = 0; }
          if (Date.now() - lastBorrowers > BORROWERS_REFRESH_MIN * 60e3) { await refreshBorrowers(); lastBorrowers = Date.now(); }
          if (Date.now() - lastFull > FULL_SCAN_SEC * 1000) { await check(true); lastFull = Date.now(); }
        } catch (e) {
          stats.lastError = `${now()} ${e.shortMessage || e.message}`;
          log("background error:", e.shortMessage || e.message);
        } finally { bgBusy = false; }
      })();
    }
    if (markets.size && Date.now() - lastBal > 60e3) { lastBal = Date.now(); refreshBalances(); }
    try { if (markets.size) await check(false); }
    catch (e) { stats.lastError = `${now()} ${e.shortMessage || e.message}`; log("hot check error:", e.shortMessage || e.message); }
    await sleep(CHECK_SEC * 1000);
  }
}
main();
