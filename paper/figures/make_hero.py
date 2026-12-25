"""Generate 1:1 print-scale Page-1 hero banner (6.51 in x 1.88 in, 300 DPI)
for Proof of Conjecture 4.11 on Reduced Universal Grobner Bases of Critical
Ideals of Trees."""
# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt

NAVY = '#1B365D'
BLUE = '#0072B2'
TEAL = '#009E73'
ORANGE = '#D55E00'
AMBER = '#E69F00'
SLATE = '#4A5568'
LIGHT_BG = '#F7F9FC'
CARD_EDGE = '#CBD5E1'


def draw_tree(ax, pos, edges, nc, ne, loop_nodes=(), path_edges=(),
              cut_nodes=(), title='', note='', note_col=NAVY):
    """Draw equal-aspect tree diagram at 1:1 print scale."""
    ax.set_xlim(-0.32, 3.45)
    ax.set_ylim(-0.51, 2.24)
    ax.set_aspect('equal', adjustable='box')
    ax.axis('off')

    pset = {tuple(sorted(e)) for e in path_edges}
    for u, v in edges:
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        if tuple(sorted((u, v))) in pset:
            ax.plot([x1, x2], [y1, y2], color=BLUE, lw=2.3, zorder=2,
                    solid_capstyle='round')
        else:
            ax.plot([x1, x2], [y1, y2], color='#94A3B8', lw=1.1,
                    ls='--', zorder=1)

    for u in loop_nodes:
        x, y = pos[u]
        dy = 0.27 if y >= 0.9 else -0.27
        ax.add_patch(mpatches.Circle((x, y + dy), 0.16, fill=False,
                                     edgecolor=ORANGE, lw=1.6, zorder=2))

    for u in cut_nodes:
        x, y = pos[u]
        ax.add_patch(mpatches.Circle((x, y), 0.29, fill=False,
                                     edgecolor=ORANGE, lw=1.4, ls=':',
                                     zorder=3))

    for u, (x, y) in pos.items():
        ax.add_patch(mpatches.Circle((x, y), 0.19, facecolor=nc[u],
                                     edgecolor=ne[u], lw=1.15, zorder=4))
        tc = 'white' if nc[u] in (NAVY, BLUE, ORANGE, TEAL) else '#0F172A'
        ax.text(x, y, str(u), ha='center', va='center', fontsize=8.0,
                fontweight='bold', color=tc, zorder=5)

    ax.text(1.56, 2.13, title, ha='center', va='top', fontsize=8.3,
            fontweight='bold', color=NAVY)
    if note:
        ax.text(1.56, -0.34, note, ha='center', va='center', fontsize=8.0,
                color=note_col, fontweight='bold', zorder=6)


def main():
    # Exact 1:1 print scale: 6.51 in x 1.88 in (aspect 3.46:1), >= 8 pt type
    fig = plt.figure(figsize=(6.51, 1.88), dpi=300, facecolor='white')
    gs = fig.add_gridspec(1, 3, width_ratios=[1.05, 1.05, 1.10],
                          wspace=0.05, left=0.01, right=0.99,
                          top=0.97, bottom=0.03)

    pos = {
        0: (0.18, 0.92),
        1: (0.98, 0.92),
        4: (0.98, 1.54),
        5: (0.98, 0.28),
        2: (1.98, 0.92),
        3: (2.86, 1.32),
        6: (2.86, 0.52),
    }
    edges = [(0, 1), (1, 2), (1, 4), (1, 5), (2, 3), (2, 6)]

    # Panel A
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.add_patch(mpatches.FancyBboxPatch(
        (-0.28, -0.45), 3.68, 2.63,
        boxstyle='round,pad=0.03,rounding_size=0.08',
        facecolor=LIGHT_BG, edgecolor=CARD_EDGE, lw=0.8, zorder=0
    ))
    nc_a = {v: (ORANGE if v in (2, 3, 6) else '#E2E8F0') for v in pos}
    ne_a = {v: (ORANGE if v in (2, 3, 6) else NAVY) for v in pos}
    draw_tree(
        ax_a, pos, edges, nc_a, ne_a,
        loop_nodes=(2, 3, 6),
        path_edges=((4, 1), (1, 5)),
        title=r'(A) Minimal 2-Matching ($j=5$)',
        note=r'$D_F = x_2 x_3 x_6 - x_3 - x_6$',
        note_col=NAVY,
    )

    # Panel B
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.add_patch(mpatches.FancyBboxPatch(
        (-0.28, -0.45), 3.68, 2.63,
        boxstyle='round,pad=0.03,rounding_size=0.08',
        facecolor=LIGHT_BG, edgecolor=CARD_EDGE, lw=0.8, zorder=0
    ))
    nc_b = {}
    ne_b = {}
    for v in pos:
        if v in (0, 2, 6):
            nc_b[v], ne_b[v] = BLUE, NAVY
        elif v == 1:
            nc_b[v], ne_b[v] = AMBER, ORANGE
        else:
            nc_b[v], ne_b[v] = TEAL, NAVY
    ax_b.add_patch(mpatches.FancyBboxPatch(
        (1.66, 0.20), 1.54, 1.44,
        boxstyle='round,pad=0.03,rounding_size=0.14',
        facecolor='#E6F4F1', edgecolor=TEAL, lw=0.95, ls='--', zorder=0.5
    ))
    draw_tree(
        ax_b, pos, edges, nc_b, ne_b,
        path_edges=((2, 3), (2, 6)),
        cut_nodes=(1,),
        title=r'(B) Separator $S=\{1\}$ ($j=6$)',
        note=r'$c_R-|S|=2 \Rightarrow \mathrm{rank}\,L(T,x(t))\leq 5$',
        note_col=TEAL,
    )

    # Panel C
    ax_c = fig.add_subplot(gs[0, 2])
    ax_c.set_xlim(0, 10)
    ax_c.set_ylim(0, 10)
    ax_c.axis('off')
    ax_c.add_patch(mpatches.FancyBboxPatch(
        (0.10, 0.14), 9.80, 9.72,
        boxstyle='round,pad=0.04,rounding_size=0.25',
        facecolor=LIGHT_BG, edgecolor=CARD_EDGE, lw=0.8, zorder=0
    ))
    ax_c.text(5.0, 9.52, '(C) Universal GB Proof', ha='center',
              va='top', fontsize=8.3, fontweight='bold', color=NAVY)
    steps = [
        (r'1. Edge-Cut Flow: $D_F \in I_j$', BLUE),
        (r'2. Min-Max: $p(R) = c_R - |S|$', TEAL),
        (r'3. Schur: $\mathrm{rank}\,L(T,x(t)) < j$', ORANGE),
        (r'4. Monic $\mathbb{Z}[X]$ Div: UGB', NAVY),
    ]
    ys = [6.95, 4.82, 2.69, 0.56]
    for idx, ((txt, col), y) in enumerate(zip(steps, ys)):
        ax_c.add_patch(mpatches.FancyBboxPatch(
            (0.45, y), 9.10, 1.58,
            boxstyle='round,pad=0.03,rounding_size=0.22',
            facecolor='white', edgecolor=col, lw=1.05, zorder=2
        ))
        ax_c.text(5.0, y + 0.79, txt, ha='center', va='center',
                  fontsize=8.0, fontweight='bold', color=col, zorder=3)
        if idx < 3:
            ax_c.annotate(
                '', xy=(5.0, ys[idx + 1] + 1.62), xytext=(5.0, y - 0.03),
                arrowprops=dict(arrowstyle='->', color=SLATE, lw=0.95),
                zorder=4
            )

    out_path = Path(__file__).resolve().parent / 'hero_corrales_valencia_banner.png'
    fig.savefig(out_path, dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    main()
