"""Draw the proof architecture and Lean 4 dependency graph for
CorralesValenciaConj411 at print scale (8 compared statements)."""
# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt

NAVY = '#1B365D'
BLUE = '#005A8C'
TEAL = '#00704F'
ORANGE = '#A84300'
SLATE = '#334155'
LIGHT_BG = '#F8FAFC'
BORDER = '#CBD5E1'

# One axis unit is one inch. The Illustrated edition prints the figure at
# its full text width of 7.14 in, so type appears slightly larger than here.
WIDTH, HEIGHT = 6.90, 2.93
Y0 = 0.47  # lower edge of the axes
COL_W, COL_GAP, COL_X0 = 1.60, 0.14, 0.04
CARD_W = 1.46


def column_x(i):
    """Left edge of column i."""
    return COL_X0 + i * (COL_W + COL_GAP)


def draw_box(ax, i, y, h, title, decl, body, col, fill='white'):
    """Draw one statement card in column i with its Lean name."""
    x = column_x(i) + (COL_W - CARD_W) / 2
    ax.add_patch(mpatches.FancyBboxPatch(
        (x, y), CARD_W, h, boxstyle='round,pad=0,rounding_size=0.05',
        facecolor=fill, edgecolor=col, lw=1.0, zorder=2))
    mid = x + CARD_W / 2
    ax.text(mid, y + h - 0.055, title, ha='center', va='top', fontsize=7.4,
            fontweight='bold', color=col, zorder=3)
    ax.text(mid, y + h - 0.205, decl, ha='center', va='top', fontsize=6.6,
            family='monospace', color=SLATE, linespacing=1.12, zorder=3)
    n_decl = decl.count('\n') + 1
    ax.text(mid, y + h - 0.240 - 0.110 * n_decl, body, ha='center', va='top',
            fontsize=7.2, color='#0F172A', linespacing=1.28, zorder=3)


def arrow(ax, start, end, col):
    """Draw one dependency arrow."""
    ax.annotate('', xy=end, xytext=start, zorder=5,
                arrowprops=dict(arrowstyle='-|>', color=col, lw=1.2,
                                mutation_scale=7, shrinkA=0, shrinkB=0))


def main():
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=300, facecolor='white')
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(Y0, Y0 + HEIGHT)
    ax.axis('off')

    ax.text(WIDTH / 2, 3.36, 'Proof architecture and Lean 4 dependency graph',
            ha='center', va='top', fontsize=9.0, fontweight='bold', color=NAVY)

    cols = [
        ('1. Minors', 'Minors.lean', BLUE),
        ('2. Path covers', 'PathCover.lean', TEAL),
        ('3. Low-rank diagonals', 'Specialization.lean', ORANGE),
        ('4. Gröbner basis', 'GroebnerBasis.lean', NAVY),
    ]
    for i, (hdr, mod, col) in enumerate(cols):
        x = column_x(i)
        ax.add_patch(mpatches.FancyBboxPatch(
            (x, 0.70), COL_W, 2.46,
            boxstyle='round,pad=0,rounding_size=0.06',
            facecolor=LIGHT_BG, edgecolor=BORDER, lw=0.8, zorder=0))
        ax.text(x + COL_W / 2, 3.11, hdr, ha='center', va='top',
                fontsize=7.8, fontweight='bold', color=col)
        ax.text(x + COL_W / 2, 2.98, mod, ha='center', va='top',
                fontsize=6.8, family='monospace', color=SLATE)

    draw_box(ax, 0, 2.19, 0.64, 'C1: Flow identity',
             'twoMatching_minor_\neq_pm_principalMinor',
             r'$\det L[r,c]=\pm D_F$', BLUE)
    draw_box(ax, 0, 1.465, 0.64, 'C2: Membership',
             'principalMinor_\nmem_criticalIdeal',
             r'$D_F\in I_j(T,X)$', BLUE)
    draw_box(ax, 0, 0.76, 0.64, 'C3: Leading term',
             'principalMinor_\nleadingTerm_universal',
             r'$\mathrm{lt}_\prec(D_F)=x_F$', BLUE)

    draw_box(ax, 1, 1.98, 0.76, 'C4: Loop sets',
             'feasibleLoopSet_\niff_pathCover',
             r'$B\supseteq$ feasible $F$' + '\n'
             r'$\Leftrightarrow\ p(R)\leq n-j$', TEAL)
    draw_box(ax, 1, 1.02, 0.66, 'C5: Min-max',
             'pathCover_minmax',
             r'$p(R)$ is the maximum' + '\n' r'of $c_R(T-S)-|S|$', TEAL)

    draw_box(ax, 2, 1.27, 1.12, 'C6: Top-degree terms',
             'topDegree_mem_\ncontains_feasible',
             r'no feasible $F\subseteq B$' + '\n'
             r'$\Rightarrow\ \mathrm{rank}\,L(T,x(t))<j$' + '\n'
             r'$\Rightarrow\ f_d(a_B,0_R)=0$' + '\n'
             r'so some $x_F\mid x^\alpha$', ORANGE)

    draw_box(ax, 3, 1.98, 0.76, 'C7: Every order',
             'candidateBasis_is\nReducedUniversal\nGrobnerBasis',
             r'$\mathcal{B}_j(T)$ reduced, all $\prec$', NAVY)
    draw_box(ax, 3, 1.02, 0.66, 'C8: Conjecture 4.11',
             'corrales_valencia_\nconj_4_11',
             'degree lexicographic case', NAVY)

    half = CARD_W / 2
    mids = [column_x(i) + COL_W / 2 for i in range(4)]
    arrow(ax, (mids[0], 2.19), (mids[0], 2.105), BLUE)
    arrow(ax, (mids[1] + half, 2.27), (mids[2] - half, 2.09), TEAL)
    arrow(ax, (mids[1] + half, 1.38), (mids[2] - half, 1.56), TEAL)
    arrow(ax, (mids[2] + half, 2.05), (mids[3] - half, 2.25), ORANGE)
    arrow(ax, (mids[3], 1.98), (mids[3], 1.68), NAVY)

    # C2 and C3 feed C7 through the corridor below the columns.
    rail_y = 0.56
    gap_x = column_x(3) - COL_GAP / 2
    ax.plot([mids[0], mids[0], gap_x, gap_x], [0.70, rail_y, rail_y, 2.60],
            color=BLUE, lw=1.1, ls='--', zorder=1)
    arrow(ax, (gap_x, 2.60), (mids[3] - half, 2.60), BLUE)
    ax.text((mids[0] + gap_x) / 2, rail_y,
            r'C2 and C3 supply the monic divisors over $\mathbb{Z}[X]$ '
            'used in C7',
            ha='center', va='center', fontsize=7.2, color=BLUE, zorder=4,
            bbox=dict(boxstyle='square,pad=0.15', facecolor='white',
                      edgecolor='none'))

    out_path = Path(__file__).resolve().parent / 'proof_architecture.png'
    fig.savefig(out_path, dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    main()
