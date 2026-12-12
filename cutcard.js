// What is a card not taken worth to a Hi-Lo counter? The cut card ends the shoe after the round in
// which it appears, so a card left in the shoe moves the shuffle one card later and adds 1 / (cards
// per round) of a round on average. This simulation measures, heads-up under the default rules:
//   - the profit of one round and the cards it uses, by the true count at the bet (spread 1–8);
//   - from those, the worth of one card left in the shoe at each count;
//   - for every hit of a stiff hand in a hot shoe (TC ≥ +2), the exact cost of standing instead,
//     from the cards actually left, and so how often standing to save the card would have paid.
//     Hits that the exact cards already make a mistake (Hi-Lo is not perfect) are left out: only
//     hands where hitting is right, but by less than the card is worth, count as tipped.
// usage: node cutcard.js <rounds>   (reads the game engine out of blackjack.html next to it)
const fs = require('fs');
const html = fs.readFileSync(require('path').join(__dirname, 'blackjack.html'), 'utf8');
const engine = html.slice(html.indexOf("'use strict';"), html.indexOf('function fmtPct'));
eval(engine + '\nglobalThis.bs = basicStrategy; globalThis.dev = deviation; globalThis.handTotal = handTotal; globalThis.mkA = makeAnalyzer;');
const S = { h17: false, das: true, surrender: true, resplitAces: false, bjPays: 1.5, decks: 6, penetration: 0.75 };
const N = +process.argv[2] || 200000, MAXBET = 8;
const RANK = ['', 'A', '2', '3', '4', '5', '6', '7', '8', '9', '10'];
const card = v => ({ rank: RANK[v], suit: '♠' });
const hiLoOf = v => (v >= 2 && v <= 6 ? 1 : v >= 7 && v <= 9 ? 0 : -1);

let shoe = [], counts = new Array(11).fill(0), cut = 0, rc = 0;
function shuffle() {
  shoe = [];
  for (let d = 0; d < S.decks; d++) for (let v = 1; v <= 10; v++) for (let k = 0; k < (v === 10 ? 16 : 4); k++) shoe.push(v);
  for (let i = shoe.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [shoe[i], shoe[j]] = [shoe[j], shoe[i]]; }
  counts.fill(0); for (const v of shoe) counts[v]++;
  cut = Math.floor(shoe.length * (1 - S.penetration));
  rc = 0;
}
const draw = (seen = true) => { const v = shoe.pop(); counts[v]--; if (seen) rc += hiLoOf(v); return v; };
function probsUnseen(hole) { const c = counts.slice(); c[hole]++; const n = c.reduce((a, b) => a + b, 0); return c.map(x => x / n); }
const trueCount = hole => rc / ((shoe.length + (hole ? 1 : 0)) / 52);
const total = vals => handTotal(vals.map(card));
const ramp = tc => Math.min(MAXBET, Math.max(1, Math.pow(2, Math.floor(tc) - 1)));
const BINS = ['TC < +2', '+2', '+3', '+4', '+5 or more'];
const binOf = tc => Math.max(0, Math.min(4, Math.floor(tc) - 1));

const bins = BINS.map(() => ({ rounds: 0, net: 0, sq: 0, cards: 0 }));
const stiff = [];   // one entry per hit of a stiff hand in a hot shoe: [bin, cost of standing in units, last deck before the cut?]
let shoes = 0;
shuffle();
const t0 = Date.now();
for (let r = 0; r < N; r++) {
  if (shoe.length <= cut) { shuffle(); shoes++; }
  const tc0 = trueCount(0), bet = ramp(tc0), b = binOf(tc0), start = shoe.length, late = shoe.length - cut <= 52;
  let net = 0;
  const p1 = draw(), up = draw(), p2 = draw(), hole = draw(false);
  const dealerBJ = (up === 1 && hole === 10) || (up === 10 && hole === 1);
  if (up === 1 && trueCount(hole) >= 3) net += dealerBJ ? 1 : -0.5;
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
        const cards = h.cards.map(card), upc = card(up);
        const a = h.splitAces ? 'S' : (dev(cards, upc, trueCount(hole), S, opts) || bs(cards, upc, S, opts));
        if (a === 'H') {
          const { total: t, soft } = total(h.cards);
          if (b > 0 && !soft && t >= 12) {
            const ev = mkA(probsUnseen(hole), S).actions(t, soft, 0, up, Object.assign({}, opts, { canSplit: false }));
            stiff.push([b, (ev.H - ev.S) * bet, late]);
          }
          h.cards.push(draw()); const t2 = total(h.cards).total; if (t2 > 21) { h.bust = true; h.done = true; } else if (t2 === 21) h.done = true;
        }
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
  const x = net * bet, B = bins[b];
  B.rounds++; B.net += x; B.sq += x * x; B.cards += start - shoe.length;
}
const secs = (Date.now() - t0) / 1000;
console.log(`${N} rounds, ${shoes} shoes, ${secs.toFixed(0)} s. Rules: 6D S17 DAS LS, 75% penetration, 3:2, heads-up, Hi-Lo with index plays, spread 1–${MAXBET}. Units are minimum bets.`);
const out = { rounds: N, shoes, bins: [] };
const worth = [];
BINS.forEach((name, i) => {
  const B = bins[i], ev = B.net / B.rounds, se = Math.sqrt(B.sq / B.rounds - ev * ev) / Math.sqrt(B.rounds), per = B.cards / B.rounds;
  worth[i] = ev / per;
  const mine = stiff.filter(s => s[0] === i), n = mine.length;
  const med = n ? mine.map(s => s[1]).sort((p, q) => p - q)[n >> 1] : 0;
  const pays = mine.filter(s => s[1] >= 0 && s[1] < worth[i]), gain = pays.reduce((sum, s) => sum + worth[i] - s[1], 0);
  console.log(`  ${name.padEnd(11)} rounds ${(100 * B.rounds / N).toFixed(1).padStart(5)}% | round worth ${ev.toFixed(3).padStart(7)} ± ${se.toFixed(3)} | cards per round ${per.toFixed(2)} | one card worth ${worth[i].toFixed(4)} ± ${(se / per).toFixed(4)}`
    + (i ? ` | stiff hits ${n} (1 per ${(B.rounds / Math.max(1, n)).toFixed(1)} rounds), median cost of standing ${med.toFixed(3)}, standing pays in ${(100 * pays.length / Math.max(1, n)).toFixed(2)}%, gain ${(gain / B.rounds * 100).toFixed(4)} per 100 rounds` : ''));
  out.bins.push({ tc: name, share: +(100 * B.rounds / N).toFixed(2), roundWorth: +ev.toFixed(4), roundWorthSe: +se.toFixed(4), cardsPerRound: +per.toFixed(3), cardWorth: +worth[i].toFixed(4),
    stiffHits: n, medianCost: +med.toFixed(4), standingPaysPct: +(100 * pays.length / Math.max(1, n)).toFixed(3), gainPer100Rounds: +(gain / B.rounds * 100).toFixed(5) });
});
const hot = stiff.length, paysAll = stiff.filter(s => s[1] >= 0 && s[1] < worth[s[0]]), gainAll = paysAll.reduce((sum, s) => sum + worth[s[0]] - s[1], 0);
const lateAll = stiff.filter(s => s[2]), latePays = lateAll.filter(s => s[1] >= 0 && s[1] < worth[s[0]]);
console.log(`Hot shoes (TC ≥ +2): ${hot} stiff hits, standing would have paid in ${paysAll.length} (${(100 * paysAll.length / hot).toFixed(2)}%); in the last deck before the cut card ${latePays.length} of ${lateAll.length}.`);
console.log(`Total gain from standing on exactly those hands: ${gainAll.toFixed(2)} units over ${shoes} shoes = ${(gainAll / shoes).toFixed(5)} per shoe; the counter's whole profit was ${(bins.reduce((s, B) => s + B.net, 0) / shoes).toFixed(3)} per shoe.`);
Object.assign(out, { hotStiffHits: hot, standingPays: paysAll.length, gainPerShoe: +(gainAll / shoes).toFixed(6), profitPerShoe: +(bins.reduce((s, B) => s + B.net, 0) / shoes).toFixed(4) });
fs.writeFileSync(require('path').join(__dirname, 'sim-cutcard.json'), JSON.stringify(out, null, 1));
