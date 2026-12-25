import json, sys, numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, LogNorm
src, dst = sys.argv[1], sys.argv[2]
m = json.load(open(src)); T = m['tallies']
D, TCB, TC0, EB, E0, AFB, AF0 = 3, 61, 30, 161, 80, 25, 12
h2 = np.array(T['h2']).reshape(D, TCB, EB); a2 = np.array(T['a2']).reshape(D, AFB, EB)
blue = LinearSegmentedColormap.from_list('b', ['#cce3fd', '#84b9f3', '#338ced', '#1b64be', '#0e3d7e'])
INK, MUTED, GRID, LINE = '#1f1f1f', '#6b6b6b', '#e6e6e6', '#b3261e'
plt.rcParams.update({'font.size': 10, 'axes.edgecolor': GRID, 'axes.labelcolor': INK, 'xtick.color': MUTED, 'ytick.color': MUTED, 'font.family': 'sans-serif'})
edges_e = (np.arange(EB + 1) - E0) / 10          # % edge
def panel(ax, H, x_edges, title, xlabel, xlim, ylabel=True):
    # colour runs over the top three decades of density; cells with under 1/1000 of the peak are left blank,
    # so that a large run does not paint every cell ever visited
    lo = max(1, H.max() / 1000)
    Hm = np.ma.masked_less(H.T, lo)
    ax.pcolormesh(x_edges, edges_e, Hm, cmap=blue, norm=LogNorm(vmin=lo, vmax=max(2, H.max())), rasterized=True)
    xc = (x_edges[:-1] + x_edges[1:]) / 2; ec = (edges_e[:-1] + edges_e[1:]) / 2
    n = H.sum(1); ok = n >= 30
    mean = (H * ec).sum(1)[ok] / n[ok]; sd = np.sqrt((H * ec**2).sum(1)[ok] / n[ok] - mean**2)
    ax.plot(xc[ok], mean, color=LINE, lw=2, label='average real edge')
    ax.plot(xc[ok], mean + sd, color=LINE, lw=1, ls='--', label='± 1 standard deviation'); ax.plot(xc[ok], mean - sd, color=LINE, lw=1, ls='--')
    ax.axhline(0, color=MUTED, lw=0.8); ax.set_xlim(*xlim); ax.set_ylim(-5, 6)
    ax.grid(True, color=GRID, lw=0.6); ax.set_axisbelow(True)
    ax.set_title(title, loc='left', color=INK, fontsize=11, fontweight='bold'); ax.set_xlabel(xlabel)
    if ylabel: ax.set_ylabel('Real edge from the exact cards (%)')
    for s in ('top', 'right'): ax.spines[s].set_visible(False)
tc_edges = (np.arange(TCB + 1) - TC0) / 2; af_edges = np.arange(AFB + 1) - AF0 - 0.5
c = m['correlation']; hl = c['Hi-Lo true count, exact']; af = c['Ace-Five count']
fig = plt.figure(figsize=(13, 9.2), facecolor='white')
gs = fig.add_gridspec(2, 6, hspace=0.42, wspace=0.9, left=0.06, right=0.98, top=0.83, bottom=0.07)
ax1 = fig.add_subplot(gs[0, 0:3]); ax2 = fig.add_subplot(gs[0, 3:6])
panel(ax1, h2.sum(0), tc_edges, f"Hi-Lo true count: correlation {hl['r']:.3f}, spread {hl['residualPct']:.2f}%", 'Hi-Lo true count at the bet', (-9, 9))
panel(ax2, a2.sum(0), af_edges, f"Ace-Five count: correlation {af['r']:.3f}, spread {af['residualPct']:.2f}%", 'Ace-Five count at the bet', (-9.5, 9.5), ylabel=False)
ax2.set_xticks(range(-8, 9, 2))
ax1.legend(loc='upper left', frameon=False, fontsize=9)
names = ['First third of the shoe', 'Middle third', 'Last third']
for d in range(3):
    ax = fig.add_subplot(gs[1, 2 * d:2 * d + 2])
    panel(ax, h2[d], tc_edges, f"{names[d]}: spread {hl['residualPctByThird'][d]:.2f}%", 'Hi-Lo true count at the bet', (-9, 9), ylabel=(d == 0))
fig.suptitle(f"How well the counts predict the real edge: {m['shoes']:,} shoes, {m['rounds']:,} rounds", x=0.06, y=0.98, ha='left', fontsize=14, fontweight='bold', color=INK)
fig.text(0.06, 0.94, 'Each cell is a group of rounds; darker blue means more rounds (logarithmic scale; cells with under 1/1000 of the peak are blank).\n"Spread" is how far the real edge typically sits from the straight-line prediction of the count. Perfect-memory player, 6 decks, 75% penetration, default rules, alone with the dealer.', fontsize=9, color=MUTED, va='top')
fig.savefig(dst, dpi=140)
