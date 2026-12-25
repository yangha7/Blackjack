// Is it worth leaving a cold shoe? A Hi-Lo counter (index plays, heads-up, default rules) walks away
// and starts a fresh shoe whenever the true count at the bet is at or below a threshold. One process
// per threshold; every process deals the same sequence of shuffles (shoe k always uses seed k), so
// the policies differ only in where they abandon a shoe.
//
// Each round is filed under the true count (rounded down) and the third of the shoe it was dealt in.
// The average result of a round in one of those cells does not depend on the leaving rule, so the
// cells are pooled over all policies and each policy is then valued as (its share of rounds in each
// cell) × (the pooled average of the cell). That removes most of the luck from the comparison; the
// raw result of each policy is printed too.
//
// The true count is the one the trainer shows: running count ÷ decks left, judged to the half deck.
// usage: node leave.js <rounds per policy>     (reads the game engine out of blackjack.html next to it)
'use strict';
const fs = require('fs');
const path = require('path');
const LEAVE = [null, -7, -6, -5, -4, -3, -2, -1];   // null = never leave
const TB = 25, T0 = 12, DEPTHS = 3;                 // true count −12 … +12, thirds of the dealt part of the shoe
const SHUFFLE_ROUNDS = 7;                           // time a shuffle or a change of table takes, in rounds (about 2 minutes heads-up)
const S = { h17: false, das: true, surrender: true, resplitAces: false, bjPays: 1.5, decks: 6, penetration: 0.75 };
const ramp = tc => Math.min(8, Math.max(1, Math.pow(2, tc - 1)));   // spread 1–8 on the rounded-down true count

function worker(leaveAt, N) {
  const html = fs.readFileSync(path.join(__dirname, 'blackjack.html'), 'utf8');
  const engine = html.slice(html.indexOf("'use strict';"), html.indexOf('function fmtPct'));
  const { bs, dev, handTotal } = new Function(engine + '\nreturn { bs: basicStrategy, dev: deviation, handTotal };')();
  const RANK = ['', 'A', '2', '3', '4', '5', '6', '7', '8', '9', '10'];
  const CARD = RANK.map(r => ({ rank: r, suit: '♠' }));
  const total = vals => handTotal(vals.map(v => CARD[v]));
  const hiLoOf = v => (v >= 2 && v <= 6 ? 1 : v >= 7 && v <= 9 ? 0 : -1);
  const FULL = 52 * S.decks, CUT = Math.floor(FULL * (1 - S.penetration)), SPAN = FULL - CUT;
  let rand;
  function seed(k) {   // sfc32 seeded through splitmix32
    let h = (k + 0x9e3779b9) | 0;
    const sm = () => { h = (h + 0x9e3779b9) | 0; let z = h; z = Math.imul(z ^ (z >>> 16), 0x85ebca6b); z = Math.imul(z ^ (z >>> 13), 0xc2b2ae35); return (z ^ (z >>> 16)) >>> 0; };
    let a = sm(), b = sm(), c = sm(), d = 1;
    rand = () => { a |= 0; b |= 0; c |= 0; d |= 0; const t = (((a + b) | 0) + d) | 0; d = (d + 1) | 0; a = b ^ (b >>> 9); b = (c + (c << 3)) | 0; c = (c << 21) | (c >>> 11); c = (c + t) | 0; return (t >>> 0) / 4294967296; };
    for (let i = 0; i < 20; i++) rand();
  }
  let shoe = [], rc = 0, shoes = 0;
  function shuffle() {
    seed(shoes++);
    shoe = [];
    for (let d = 0; d < S.decks; d++) for (let v = 1; v <= 10; v++) for (let k = 0; k < (v === 10 ? 16 : 4); k++) shoe.push(v);
    for (let i = shoe.length - 1; i > 0; i--) { const j = Math.floor(rand() * (i + 1)); const t = shoe[i]; shoe[i] = shoe[j]; shoe[j] = t; }
    rc = 0;
  }
  const draw = (seen = true) => { const v = shoe.pop(); if (seen) rc += hiLoOf(v); return v; };
  const trueCount = extra => rc / Math.max(0.5, Math.round((shoe.length + extra) / 26) / 2);

  const n = new Float64Array(TB * DEPTHS), sum = new Float64Array(TB * DEPTHS), sq = new Float64Array(TB * DEPTHS);
  let left = 0, rawFlat = 0, rawFlat2 = 0, rawSpread = 0, rawSpread2 = 0, wagered = 0;
  shuffle();
  for (let r = 0; r < N; r++) {
    if (shoe.length <= CUT) shuffle();
    else if (leaveAt !== null && trueCount(0) <= leaveAt) { left++; shuffle(); }
    const tcf = Math.floor(trueCount(0)), cell = Math.min(TB - 1, Math.max(0, tcf + T0)) * DEPTHS + Math.min(DEPTHS - 1, Math.floor((FULL - shoe.length) * DEPTHS / SPAN));
    let net = 0;
    const p1 = draw(), up = draw(), p2 = draw(), hole = draw(false);
    const dealerBJ = (up === 1 && hole === 10) || (up === 10 && hole === 1);
    if (up === 1 && trueCount(1) >= 3) net += dealerBJ ? 1 : -0.5;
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
          const cards = h.cards.map(v => CARD[v]), upc = CARD[up];
          const a = h.splitAces ? 'S' : (dev(cards, upc, trueCount(1), S, opts) || bs(cards, upc, S, opts));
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
    rc += hiLoOf(hole);
    const bet = ramp(tcf), x = net * bet;
    n[cell]++; sum[cell] += net; sq[cell] += net * net;
    rawFlat += net; rawFlat2 += net * net; rawSpread += x; rawSpread2 += x * x; wagered += bet;
  }
  process.send({ leaveAt, rounds: N, shoes, left, rawFlat, rawFlat2, rawSpread, rawSpread2, wagered, n: Array.from(n), sum: Array.from(sum), sq: Array.from(sq) });
}

function report(res, secs) {
  res.sort((a, b) => LEAVE.indexOf(a.leaveAt) - LEAVE.indexOf(b.leaveAt));
  const cells = TB * DEPTHS, pn = new Float64Array(cells), ps = new Float64Array(cells), pq = new Float64Array(cells);
  for (const r of res) for (let c = 0; c < cells; c++) { pn[c] += r.n[c]; ps[c] += r.sum[c]; pq[c] += r.sq[c]; }
  const mean = c => (pn[c] ? ps[c] / pn[c] : 0), varOfMean = c => (pn[c] > 1 ? (pq[c] / pn[c] - mean(c) ** 2) / pn[c] : 0);
  const N = res[0].rounds, base = res[0];
  console.log(`${N} rounds per policy, ${secs.toFixed(0)} s. Rules: 6D S17 DAS LS, 75% penetration, 3:2, heads-up, Hi-Lo with index plays. Units are minimum bets; ± is one standard error.`);
  console.log('\nEdge of one round by true count (flat bet, pooled over all policies), and its share of rounds when the player never leaves');
  const out = { roundsPerPolicy: N, byTrueCount: [], policies: [] };
  for (let t = 0; t < TB; t++) {
    let k = 0, s = 0, q = 0, share = 0;
    for (let d = 0; d < DEPTHS; d++) { const c = t * DEPTHS + d; k += pn[c]; s += ps[c]; q += pq[c]; share += base.n[c]; }
    if (k < 1000) continue;
    const m = s / k, se = Math.sqrt((q / k - m * m) / k), tc = t - T0;
    console.log(`  ${((t === 0 ? '≤ ' : t === TB - 1 ? '≥ ' : '') + (tc > 0 ? '+' : tc < 0 ? '−' : '') + Math.abs(tc)).padEnd(6)} ${(100 * share / N).toFixed(3).padStart(7)}% of rounds | ${(100 * m).toFixed(2).padStart(6)}% ± ${(100 * se).toFixed(2)}`);
    out.byTrueCount.push({ tc, sharePct: +(100 * share / N).toFixed(4), edgePct: +(100 * m).toFixed(3), sePct: +(100 * se).toFixed(3) });
  }
  console.log('\nPer 100 rounds played. "value" uses the pooled cells; "gain" is against never leaving; "raw" is what this policy actually won.');
  const value = (r, w) => { let v = 0; for (let c = 0; c < cells; c++) v += r.n[c] * w(c) * mean(c); return 100 * v / r.rounds; };
  // standard error of the difference from never leaving: the same pooled cell means on both sides, so only the change in shares counts
  const gainSe = (r, w) => { let v = 0; for (let c = 0; c < cells; c++) { const d = (r.n[c] / r.rounds - base.n[c] / base.rounds) * w(c); v += d * d * varOfMean(c); } return 100 * Math.sqrt(v); };
  const wFlat = () => 1, wSpread = c => ramp(Math.floor(c / DEPTHS) - T0);
  for (const r of res) {
    const flat = value(r, wFlat), spread = value(r, wSpread), per100 = r.rounds / 100;
    const rawF = r.rawFlat / per100, rawFse = 100 * Math.sqrt((r.rawFlat2 / r.rounds - (r.rawFlat / r.rounds) ** 2) / r.rounds);
    const rawS = r.rawSpread / per100, rawSse = 100 * Math.sqrt((r.rawSpread2 / r.rounds - (r.rawSpread / r.rounds) ** 2) / r.rounds);
    const shoesPer100 = r.shoes / per100, slow = 100 / (100 + SHUFFLE_ROUNDS * shoesPer100), slow0 = 100 / (100 + SHUFFLE_ROUNDS * base.shoes / (base.rounds / 100));
    const name = r.leaveAt === null ? 'never leave' : `leave at ${r.leaveAt <= 0 ? '−' : '+'}${Math.abs(r.leaveAt)} or worse`;
    console.log(`  ${name.padEnd(20)} shoes left early ${(100 * r.left / r.shoes).toFixed(1).padStart(5)}% | rounds per shoe ${(r.rounds / r.shoes).toFixed(1).padStart(5)} | flat: value ${flat.toFixed(3).padStart(7)}, gain ${(flat - value(base, wFlat)).toFixed(3).padStart(6)} ± ${gainSe(r, wFlat).toFixed(3)}, raw ${rawF.toFixed(3).padStart(7)} ± ${rawFse.toFixed(3)} | spread 1–8: value ${spread.toFixed(3).padStart(6)}, gain ${(spread - value(base, wSpread)).toFixed(3).padStart(6)} ± ${gainSe(r, wSpread).toFixed(3)}, raw ${rawS.toFixed(3).padStart(6)} ± ${rawSse.toFixed(3)} | spread, per 100 rounds of time with a shuffle costing ${SHUFFLE_ROUNDS} rounds: ${(spread * slow).toFixed(3)} (never leave ${(value(base, wSpread) * slow0).toFixed(3)})`);
    out.policies.push({ leaveAt: r.leaveAt, shoes: r.shoes, leftEarlyPct: +(100 * r.left / r.shoes).toFixed(2), roundsPerShoe: +(r.rounds / r.shoes).toFixed(2),
      flat: +flat.toFixed(4), flatGain: +(flat - value(base, wFlat)).toFixed(4), flatGainSe: +gainSe(r, wFlat).toFixed(4), flatRaw: +rawF.toFixed(4), flatRawSe: +rawFse.toFixed(4),
      spread: +spread.toFixed(4), spreadGain: +(spread - value(base, wSpread)).toFixed(4), spreadGainSe: +gainSe(r, wSpread).toFixed(4), spreadRaw: +rawS.toFixed(4), spreadRawSe: +rawSse.toFixed(4),
      avgBet: +(r.wagered / r.rounds).toFixed(3), spreadPer100WithShuffleTime: +(spread * slow).toFixed(4) });
  }
  fs.writeFileSync(path.join(__dirname, 'sim-leave.json'), JSON.stringify(out, null, 1));
}

if (process.argv[2] === 'worker') worker(process.argv[3] === 'never' ? null : +process.argv[3], +process.argv[4]);
else {
  const N = +process.argv[2] || 1000000, t0 = Date.now(), res = [];
  for (const l of LEAVE) {
    const p = require('child_process').fork(__filename, ['worker', l === null ? 'never' : String(l), String(N)]);
    p.on('message', m => { res.push(m); if (res.length === LEAVE.length) report(res, (Date.now() - t0) / 1000); });
  }
}
