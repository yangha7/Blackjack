// How well do the Hi-Lo true count and the Ace-Five count predict the real edge?
// A perfect-memory player plays heads-up under the default rules (flat bet, best play for the exact
// cards left). Before every round the script records the Hi-Lo true count, the Ace-Five count, the
// cards left and the edge computed from the exact composition, then plays the round and records the
// result. Tallies only, plus a 1-in-200 sample of raw rounds for scatter plots.
//
// The work is cut into numbered chunks of shoes; chunk k always uses random seed k, so any chunk can
// be re-run. Each worker process keeps its running tallies in <dir>/w<i>.json, rewritten after every
// chunk, so a run can be stopped and resumed and merged at any time.
//
//   node countedge.js start <shoes> [workers=8] [shoesPerChunk=250] [dir=sim-countedge]   start or resume, detached
//   node countedge.js merge [dir]      add up what is there, print the tables, write <dir>/merged.json
//   node countedge.js stop  [dir]      workers finish their current chunk and exit
//   node countedge.js worker <i> <dir> (used by start)
'use strict';
const fs = require('fs');
const path = require('path');

// ---------------------------------------------------------------- layout of the tallies
const DEPTHS = 3;                       // thirds of the cards dealt before the cut card
const TCB = 61, TC0 = 30;               // true count in bins of 0.5 from −15 to +15; bin i covers [(i − 30) / 2, (i − 29) / 2)
const EB = 161, E0 = 80;                // edge in bins of 0.1% from −8% to +8%
const AFB = 25, AF0 = 12;               // Ace-Five running count from −12 to +12
const MOM = 5;                          // per bin: rounds, Σedge, Σedge², Σresult, Σresult²
const SIZES = {
  h2: DEPTHS * TCB * EB,                // rounds by depth × Hi-Lo true count × edge
  a2: DEPTHS * AFB * EB,                // rounds by depth × Ace-Five count × edge
  mTc: DEPTHS * TCB * MOM,              // moments by exact true count
  mTcEst: DEPTHS * TCB * MOM,           // moments by the true count a player estimates (decks left to the half deck)
  mAf: DEPTHS * AFB * MOM,              // moments by Ace-Five count
  eb: EB * 4,                           // by predicted edge: rounds, Σedge, Σresult, Σresult²
  corr: 3 * DEPTHS * 6,                 // for tc, tcEst, af: n, Σx, Σx², Σe, Σe², Σxe
};
const clip = (x, n) => (x < 0 ? 0 : x >= n ? n - 1 : x);
const newTallies = () => Object.fromEntries(Object.keys(SIZES).map(k => [k, new Float64Array(SIZES[k])]));
const blank = () => ({ shoes: 0, rounds: 0, secs: 0, chunks: [], tallies: newTallies() });
function loadState(file) {
  const j = JSON.parse(fs.readFileSync(file, 'utf8'));
  for (const k in SIZES) j.tallies[k] = Float64Array.from(j.tallies[k]);
  return j;
}
function saveState(file, st) {
  const out = Object.assign({}, st, { tallies: Object.fromEntries(Object.keys(SIZES).map(k => [k, Array.from(st.tallies[k])])) });
  fs.writeFileSync(file + '.tmp', JSON.stringify(out));
  fs.renameSync(file + '.tmp', file);
}
const stateFiles = dir => fs.readdirSync(dir).filter(f => /^w\d+\.json$/.test(f)).map(f => path.join(dir, f));

// ---------------------------------------------------------------- the simulation (worker)
function worker(idx, dir) {
  const run = JSON.parse(fs.readFileSync(path.join(dir, 'run.json'), 'utf8'));
  const html = fs.readFileSync(path.join(__dirname, 'blackjack.html'), 'utf8');
  const engine = html.slice(html.indexOf("'use strict';"), html.indexOf('function fmtPct'));
  const { handTotal, mkA } = new Function(engine + '\nreturn { handTotal, mkA: makeAnalyzer };')();
  const S = { h17: false, das: true, surrender: true, resplitAces: false, bjPays: 1.5, decks: 6, penetration: 0.75 };
  const RANK = ['', 'A', '2', '3', '4', '5', '6', '7', '8', '9', '10'];
  const card = v => ({ rank: RANK[v], suit: '♠' });
  const total = vals => handTotal(vals.map(card));
  const hiLoOf = v => (v >= 2 && v <= 6 ? 1 : v >= 7 && v <= 9 ? 0 : -1);
  const aceFiveOf = v => (v === 5 ? 1 : v === 1 ? -1 : 0);
  const FULL = 52 * S.decks, CUT = Math.floor(FULL * (1 - S.penetration)), SPAN = FULL - CUT;

  // sfc32, seeded from the chunk number through splitmix32: the same chunk always deals the same shoes
  let rand;
  function seed(k) {
    let h = (k + 0x9e3779b9) | 0;
    const sm = () => { h = (h + 0x9e3779b9) | 0; let z = h; z = Math.imul(z ^ (z >>> 16), 0x85ebca6b); z = Math.imul(z ^ (z >>> 13), 0xc2b2ae35); return (z ^ (z >>> 16)) >>> 0; };
    let a = sm(), b = sm(), c = sm(), d = 1;
    rand = () => { a |= 0; b |= 0; c |= 0; d |= 0; const t = (((a + b) | 0) + d) | 0; d = (d + 1) | 0; a = b ^ (b >>> 9); b = (c + (c << 3)) | 0; c = (c << 21) | (c >>> 11); c = (c + t) | 0; return (t >>> 0) / 4294967296; };
    for (let i = 0; i < 20; i++) rand();
  }

  let shoe = [], counts = new Array(11).fill(0), rc = 0, af = 0;
  function shuffle() {
    shoe = [];
    for (let d = 0; d < S.decks; d++) for (let v = 1; v <= 10; v++) for (let k = 0; k < (v === 10 ? 16 : 4); k++) shoe.push(v);
    for (let i = shoe.length - 1; i > 0; i--) { const j = Math.floor(rand() * (i + 1)); const t = shoe[i]; shoe[i] = shoe[j]; shoe[j] = t; }
    counts.fill(0); for (const v of shoe) counts[v]++;
    rc = 0; af = 0;
  }
  const draw = (seen = true) => { const v = shoe.pop(); counts[v]--; if (seen) { rc += hiLoOf(v); af += aceFiveOf(v); } return v; };
  function probsUnseen(hole) { const c = counts.slice(); if (hole) c[hole]++; const n = c.reduce((x, y) => x + y, 0); return c.map(x => x / n); }
  function decide(vals, up, hole, opts) {
    const { total: t, soft } = total(vals);
    const pairVal = opts.canSplit && vals.length === 2 && vals[0] === vals[1] ? vals[0] : 0;
    const evs = mkA(probsUnseen(hole), S).actions(t, soft, pairVal, up, Object.assign({}, opts, { canSplit: !!pairVal }));
    return Object.keys(evs).reduce((b, k) => (evs[k] > evs[b] ? k : b));
  }
  function playRound() {   // result per unit bet
    let net = 0;
    const p1 = draw(), up = draw(), p2 = draw(), hole = draw(false);
    const dealerBJ = (up === 1 && hole === 10) || (up === 10 && hole === 1);
    if (up === 1 && probsUnseen(hole)[10] > 1 / 3) net += dealerBJ ? 1 : -0.5;
    const playerBJ = (p1 === 1 && p2 === 10) || (p1 === 10 && p2 === 1);
    if (dealerBJ) net += playerBJ ? 0 : -1;
    else if (playerBJ) net += S.bjPays;
    else {
      const hands = [{ cards: [p1, p2], bet: 1, fromSplit: false, splitAces: false, done: false, bust: false, surrendered: false }];
      for (let i = 0; i < hands.length; i++) {
        const h = hands[i];
        while (!h.done) {
          const two = h.cards.length === 2;
          const opts = { canHit: !h.splitAces, canDouble: two && !h.splitAces && (!h.fromSplit || S.das),
            canSplit: two && h.cards[0] === h.cards[1] && hands.length < 4 && !(h.cards[0] === 1 && h.fromSplit && !S.resplitAces),
            canSurrender: S.surrender && two && !h.fromSplit && hands.length === 1 };
          const a = h.splitAces ? 'S' : decide(h.cards, up, hole, opts);
          if (a === 'H') { h.cards.push(draw()); const t = total(h.cards).total; if (t > 21) { h.bust = true; h.done = true; } else if (t === 21) h.done = true; }
          else if (a === 'S') h.done = true;
          else if (a === 'D') { h.bet = 2; h.cards.push(draw()); if (total(h.cards).total > 21) h.bust = true; h.done = true; }
          else if (a === 'R') { h.surrendered = true; h.done = true; }
          else if (a === 'P') {
            const aces = h.cards[0] === 1;
            const h2 = { cards: [h.cards[1]], bet: 1, fromSplit: true, splitAces: aces, done: false, bust: false, surrendered: false };
            h.cards = [h.cards[0]]; h.fromSplit = true; h.splitAces = aces;
            hands.splice(i + 1, 0, h2);
            h.cards.push(draw()); h2.cards.push(draw());
            if (aces) { h.done = true; h2.done = true; }
          }
        }
      }
      const dealer = [up, hole];
      if (hands.some(h => !h.bust && !h.surrendered)) {
        for (;;) { const { total: t, soft } = total(dealer); if (t > 17 || (t === 17 && !(soft && S.h17))) break; dealer.push(draw()); }
      }
      const d = total(dealer).total;
      for (const h of hands) {
        if (h.surrendered) { net -= 0.5; continue; }
        const t = total(h.cards).total;
        if (h.bust) net -= h.bet; else if (d > 21 || t > d) net += h.bet; else if (t < d) net -= h.bet;
      }
    }
    rc += hiLoOf(hole); af += aceFiveOf(hole);
    return net;
  }

  const file = path.join(dir, `w${idx}.json`), sampleFile = path.join(dir, `w${idx}-sample.jsonl`);
  const st = fs.existsSync(file) ? loadState(file) : blank();
  const T = st.tallies;
  const done = new Set();   // chunks finished by anyone, so a resume with a different number of workers repeats nothing
  for (const f of stateFiles(dir)) for (const c of JSON.parse(fs.readFileSync(f, 'utf8')).chunks) done.add(c);
  const mom = (arr, base, e, net) => { arr[base]++; arr[base + 1] += e; arr[base + 2] += e * e; arr[base + 3] += net; arr[base + 4] += net * net; };
  const cor = (which, d, x, e) => { const b = (which * DEPTHS + d) * 6, c = T.corr; c[b]++; c[b + 1] += x; c[b + 2] += x * x; c[b + 3] += e; c[b + 4] += e * e; c[b + 5] += x * e; };

  for (let chunk = idx; chunk < run.chunks; chunk += run.workers) {
    if (done.has(chunk)) continue;
    if (fs.existsSync(path.join(dir, 'STOP'))) { console.log(`worker ${idx}: stop requested`); return; }
    const t0 = Date.now(), sample = [];
    let rounds = 0;
    seed(chunk);
    for (let s = 0; s < run.shoesPerChunk; s++) {
      shuffle();
      while (shoe.length > CUT) {
        const n = shoe.length, rc0 = rc, af0 = af;
        const tc = rc0 / (n / 52), tcEst = rc0 / Math.max(0.5, Math.round(n / 26) / 2);
        const e = mkA(probsUnseen(0), S).roundEV();
        const net = playRound();
        const d = Math.min(DEPTHS - 1, Math.floor((FULL - n) * DEPTHS / SPAN));
        const tb = clip(Math.floor(tc * 2) + TC0, TCB), tbe = clip(Math.floor(tcEst * 2) + TC0, TCB), ab = clip(af0 + AF0, AFB), ebin = clip(Math.floor(e * 1000) + E0, EB);
        T.h2[(d * TCB + tb) * EB + ebin]++;
        T.a2[(d * AFB + ab) * EB + ebin]++;
        mom(T.mTc, (d * TCB + tb) * MOM, e, net);
        mom(T.mTcEst, (d * TCB + tbe) * MOM, e, net);
        mom(T.mAf, (d * AFB + ab) * MOM, e, net);
        const q = ebin * 4; T.eb[q]++; T.eb[q + 1] += e; T.eb[q + 2] += net; T.eb[q + 3] += net * net;
        cor(0, d, tc, e); cor(1, d, tcEst, e); cor(2, d, af0, e);
        if (rand() < 1 / 200) sample.push([n, rc0, af0, Math.round(e * 1e5), net]);   // cards left, running count, Ace-Five, edge × 1e5, result
        rounds++;
      }
    }
    st.shoes += run.shoesPerChunk; st.rounds += rounds; st.secs += (Date.now() - t0) / 1000; st.chunks.push(chunk);
    fs.appendFileSync(sampleFile, JSON.stringify({ chunk, rows: sample }) + '\n');
    saveState(file, st);
    console.log(`worker ${idx}: chunk ${chunk} done, ${rounds} rounds in ${((Date.now() - t0) / 1000).toFixed(1)} s`);
  }
  console.log(`worker ${idx}: finished`);
}

// ---------------------------------------------------------------- start / stop
function start(shoes, workers, shoesPerChunk, dir) {
  fs.mkdirSync(dir, { recursive: true });
  const runFile = path.join(dir, 'run.json');
  if (fs.existsSync(runFile)) {   // a resume keeps the chunk size, or the seeds would mean different shoes
    const old = JSON.parse(fs.readFileSync(runFile, 'utf8'));
    if (old.shoesPerChunk !== shoesPerChunk) { console.log(`This directory was run with ${old.shoesPerChunk} shoes per chunk; using that.`); shoesPerChunk = old.shoesPerChunk; }
  }
  const run = { shoes, workers, shoesPerChunk, chunks: Math.ceil(shoes / shoesPerChunk), started: new Date().toISOString() };
  fs.writeFileSync(runFile, JSON.stringify(run));
  if (fs.existsSync(path.join(dir, 'STOP'))) fs.unlinkSync(path.join(dir, 'STOP'));
  const { spawn } = require('child_process');
  const pids = [];
  for (let i = 0; i < workers; i++) {
    const log = fs.openSync(path.join(dir, `w${i}.log`), 'a');
    const p = spawn(process.execPath, [__filename, 'worker', String(i), dir], { detached: true, stdio: ['ignore', log, log] });
    p.unref(); pids.push(p.pid);
  }
  fs.writeFileSync(path.join(dir, 'pids.json'), JSON.stringify(pids));
  console.log(`Started ${workers} workers for ${run.chunks} chunks of ${shoesPerChunk} shoes in ${dir} (pids ${pids.join(' ')}).`);
}

// ---------------------------------------------------------------- merge and report
function merge(dir) {
  const run = JSON.parse(fs.readFileSync(path.join(dir, 'run.json'), 'utf8'));
  const all = blank(), T = all.tallies;
  for (const f of stateFiles(dir)) {
    const s = loadState(f);
    all.shoes += s.shoes; all.rounds += s.rounds; all.secs += s.secs; all.chunks.push(...s.chunks);
    for (const k in SIZES) for (let i = 0; i < SIZES[k]; i++) T[k][i] += s.tallies[k][i];
  }
  const elapsed = (Date.now() - new Date(run.started)) / 1000, left = run.chunks - all.chunks.length;
  console.log(`${all.shoes} of ${run.shoes} shoes (${all.chunks.length} of ${run.chunks} chunks), ${all.rounds} rounds. Work done: ${(all.secs / 3600).toFixed(2)} core-hours, ${(all.secs / Math.max(1, all.shoes)).toFixed(4)} core-seconds per shoe.`);
  if (left) console.log(`Since this start: ${(elapsed / 60).toFixed(1)} min. At ${run.workers} workers the rest needs about ${(left * run.shoesPerChunk * all.secs / Math.max(1, all.shoes) / run.workers / 3600).toFixed(2)} h.`);
  if (!all.rounds) return;
  const pct = x => (100 * x).toFixed(3);
  // moments summed over depths (or one depth) for a bin
  const sumMom = (arr, bins, b, depth) => { const m = [0, 0, 0, 0, 0]; for (let d = 0; d < DEPTHS; d++) if (depth == null || depth === d) for (let k = 0; k < MOM; k++) m[k] += arr[(d * bins + b) * MOM + k]; return m; };
  const stat = m => { const n = m[0], e = m[1] / n, sd = Math.sqrt(Math.max(0, m[2] / n - e * e)), r = m[3] / n, rse = Math.sqrt(Math.max(0, m[4] / n - r * r) / n); return { n, e, sd, r, rse }; };
  const corr = (which, depth) => { const c = [0, 0, 0, 0, 0, 0]; for (let d = 0; d < DEPTHS; d++) if (depth == null || depth === d) for (let k = 0; k < 6; k++) c[k] += T.corr[(which * DEPTHS + d) * 6 + k];
    const n = c[0], mx = c[1] / n, me = c[3] / n, vx = c[2] / n - mx * mx, ve = c[4] / n - me * me, cov = c[5] / n - mx * me;
    return { r: cov / Math.sqrt(vx * ve), slope: cov / vx, intercept: me - cov / vx * mx, resid: Math.sqrt(Math.max(0, ve - cov * cov / vx)), sdEdge: Math.sqrt(ve) }; };
  const out = { shoes: all.shoes, rounds: all.rounds, coreSecondsPerShoe: +(all.secs / all.shoes).toFixed(3), correlation: {}, byTrueCount: [], byAceFive: [], byEdge: [], wrongSide: {} };

  console.log('\nCorrelation with the real edge (slope and intercept of the best straight line, in % edge; residual = spread of the real edge around that line)');
  ['Hi-Lo true count, exact', 'Hi-Lo true count, decks to the half', 'Ace-Five count'].forEach((name, w) => {
    const parts = [null, 0, 1, 2].map(d => corr(w, d));
    console.log(`  ${name.padEnd(36)} r = ${parts[0].r.toFixed(4)} | edge = ${pct(parts[0].intercept)}% + ${pct(parts[0].slope)}% per point | residual ${pct(parts[0].resid)}% | r by third of the shoe: ${parts.slice(1).map(p => p.r.toFixed(3)).join(', ')} | residual by third: ${parts.slice(1).map(p => pct(p.resid)).join(', ')}`);
    out.correlation[name] = { r: +parts[0].r.toFixed(4), interceptPct: +pct(parts[0].intercept), slopePct: +pct(parts[0].slope), residualPct: +pct(parts[0].resid), rByThird: parts.slice(1).map(p => +p.r.toFixed(4)), residualPctByThird: parts.slice(1).map(p => +pct(p.resid)) };
  });

  console.log('\nBy Hi-Lo true count (exact; whole-number bins): share of rounds | mean real edge ± spread of the edge within the bin | share with edge > 0 | actual result ± s.e.');
  for (let t = -8; t <= 8; t++) {
    // whole-number bin [t, t + 1), with everything beyond ±8 gathered into the end bins
    const lo = t === -8 ? 0 : (t * 2 + TC0), hi = t === 8 ? TCB - 1 : (t * 2 + TC0 + 1);
    const m = [0, 0, 0, 0, 0]; let pos = 0;
    for (let b = lo; b <= hi; b++) { const x = sumMom(T.mTc, TCB, b); for (let k = 0; k < MOM; k++) m[k] += x[k];
      for (let d = 0; d < DEPTHS; d++) for (let e = E0; e < EB; e++) pos += T.h2[(d * TCB + b) * EB + e]; }
    if (!m[0]) continue;
    const s = stat(m), name = (t === -8 ? '−8 or less' : t === 8 ? '+8 or more' : (t >= 0 ? '+' : '−') + Math.abs(t)).padEnd(11);
    console.log(`  ${name} ${(100 * s.n / all.rounds).toFixed(2).padStart(6)}% | edge ${pct(s.e).padStart(7)}% ± ${pct(s.sd)} | edge > 0 in ${(100 * pos / s.n).toFixed(1).padStart(5)}% | result ${pct(s.r).padStart(7)}% ± ${pct(s.rse)}`);
    out.byTrueCount.push({ tc: t, sharePct: +(100 * s.n / all.rounds).toFixed(3), edgePct: +pct(s.e), spreadPct: +pct(s.sd), positivePct: +(100 * pos / s.n).toFixed(2), resultPct: +pct(s.r), resultSePct: +pct(s.rse) });
  }

  console.log('\nBy Ace-Five count: share of rounds | mean real edge ± spread | actual result ± s.e.');
  for (let a = -6; a <= 6; a++) {
    const lo = a === -6 ? 0 : a + AF0, hi = a === 6 ? AFB - 1 : a + AF0, m = [0, 0, 0, 0, 0];
    for (let b = lo; b <= hi; b++) { const x = sumMom(T.mAf, AFB, b); for (let k = 0; k < MOM; k++) m[k] += x[k]; }
    if (!m[0]) continue;
    const s = stat(m), name = (a === -6 ? '−6 or less' : a === 6 ? '+6 or more' : (a >= 0 ? '+' : '−') + Math.abs(a)).padEnd(11);
    console.log(`  ${name} ${(100 * s.n / all.rounds).toFixed(2).padStart(6)}% | edge ${pct(s.e).padStart(7)}% ± ${pct(s.sd)} | result ${pct(s.r).padStart(7)}% ± ${pct(s.rse)}`);
    out.byAceFive.push({ count: a, sharePct: +(100 * s.n / all.rounds).toFixed(3), edgePct: +pct(s.e), spreadPct: +pct(s.sd), resultPct: +pct(s.r), resultSePct: +pct(s.rse) });
  }

  console.log('\nIs the predicted edge honest? By predicted edge (bands of 0.5%): share of rounds | mean predicted | actual result ± s.e.');
  for (let lo = -3; lo < 4; lo += 0.5) {
    const m = [0, 0, 0, 0];
    for (let b = 0; b < EB; b++) { const e = (b - E0) / 10; if ((e >= lo || lo === -3) && (e < lo + 0.5 || lo === 3.5)) for (let k = 0; k < 4; k++) m[k] += T.eb[b * 4 + k]; }
    if (!m[0]) continue;
    const n = m[0], r = m[2] / n, rse = Math.sqrt(Math.max(0, m[3] / n - r * r) / n);
    const name = (lo === -3 ? 'below −2.5%' : lo === 3.5 ? '+3.5% or more' : `${lo >= 0 ? '+' : '−'}${Math.abs(lo).toFixed(1)}% to ${lo + 0.5 >= 0 ? '+' : '−'}${Math.abs(lo + 0.5).toFixed(1)}%`).padEnd(16);
    console.log(`  ${name} ${(100 * n / all.rounds).toFixed(2).padStart(6)}% | predicted ${pct(m[1] / n).padStart(7)}% | result ${pct(r).padStart(7)}% ± ${pct(rse)}`);
    out.byEdge.push({ from: lo, sharePct: +(100 * n / all.rounds).toFixed(3), predictedPct: +pct(m[1] / n), resultPct: +pct(r), resultSePct: +pct(rse) });
  }

  console.log('\nPredicted edge against actual result, by third of the shoe: share of rounds | mean predicted | actual result ± s.e. | difference');
  out.byThird = [];
  for (let d = 0; d < DEPTHS; d++) {
    const m = [0, 0, 0, 0, 0];
    for (let b = 0; b < TCB; b++) { const x = sumMom(T.mTc, TCB, b, d); for (let k = 0; k < MOM; k++) m[k] += x[k]; }
    if (!m[0]) continue;
    const s = stat(m);
    console.log(`  ${['first', 'middle', 'last'][d].padEnd(7)} ${(100 * s.n / all.rounds).toFixed(1).padStart(5)}% | predicted ${pct(s.e).padStart(7)}% | result ${pct(s.r).padStart(7)}% ± ${pct(s.rse)} | ${pct(s.r - s.e).padStart(7)}%`);
    out.byThird.push({ third: d + 1, sharePct: +(100 * s.n / all.rounds).toFixed(2), predictedPct: +pct(s.e), resultPct: +pct(s.r), resultSePct: +pct(s.rse) });
  }

  // Hi-Lo on the wrong side of the real edge
  let hot = 0, hotNeg = 0, cold = 0, coldPos = 0, posAll = 0;
  for (let d = 0; d < DEPTHS; d++) for (let b = 0; b < TCB; b++) for (let e = 0; e < EB; e++) {
    const n = T.h2[(d * TCB + b) * EB + e]; if (!n) continue;
    const tcLo = (b - TC0) / 2, positive = e >= E0;
    if (positive) posAll += n;
    if (tcLo >= 2) { hot += n; if (!positive) hotNeg += n; }
    if (tcLo < 1) { cold += n; if (positive) coldPos += n; }
  }
  console.log(`\nWrong side: the real edge is positive in ${(100 * posAll / all.rounds).toFixed(1)}% of rounds. Of the rounds at true count +2 or more (${(100 * hot / all.rounds).toFixed(1)}%), the edge is negative in ${(100 * hotNeg / hot).toFixed(1)}%. Of the rounds below +1 (${(100 * cold / all.rounds).toFixed(1)}%), the edge is positive in ${(100 * coldPos / cold).toFixed(1)}%.`);
  out.wrongSide = { positivePct: +(100 * posAll / all.rounds).toFixed(2), hotSharePct: +(100 * hot / all.rounds).toFixed(2), hotNegativePct: +(100 * hotNeg / hot).toFixed(2), coldSharePct: +(100 * cold / all.rounds).toFixed(2), coldPositivePct: +(100 * coldPos / cold).toFixed(2) };

  // the sample: one line per chunk, kept once and only for chunks that are in the tallies
  const keep = new Set(all.chunks), seen = new Set();
  let rows = 0;
  for (const f of fs.readdirSync(dir).filter(f => /-sample\.jsonl$/.test(f))) for (const line of fs.readFileSync(path.join(dir, f), 'utf8').split('\n')) {
    if (!line) continue;
    const j = JSON.parse(line);
    if (!keep.has(j.chunk) || seen.has(j.chunk)) continue;
    seen.add(j.chunk); rows += j.rows.length;
  }
  console.log(`Sample for scatter plots: ${rows} rounds.`);
  out.sampleRounds = rows;
  out.tallies = Object.fromEntries(Object.keys(SIZES).map(k => [k, Array.from(T[k])]));
  fs.writeFileSync(path.join(dir, 'merged.json'), JSON.stringify(out));
}

// ---------------------------------------------------------------- command line
const [cmd, ...args] = process.argv.slice(2);
const DEFAULT_DIR = path.join(__dirname, 'sim-countedge');
if (cmd === 'worker') worker(+args[0], args[1]);
else if (cmd === 'start') start(+args[0] || 2000, +args[1] || 8, +args[2] || 250, args[3] || DEFAULT_DIR);
else if (cmd === 'merge') merge(args[0] || DEFAULT_DIR);
else if (cmd === 'stop') { fs.writeFileSync(path.join(args[0] || DEFAULT_DIR, 'STOP'), ''); console.log('Stop requested: each worker exits after its current chunk.'); }
else console.log('usage: node countedge.js start <shoes> [workers] [shoesPerChunk] [dir] | merge [dir] | stop [dir]');
