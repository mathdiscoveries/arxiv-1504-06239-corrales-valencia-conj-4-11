"""Draw the exact diagonal scaling separation on T_7 at print scale."""
# Standard Library
from fractions import Fraction
import json
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

NAVY = '#1B365D'
BLUE = '#005A8C'
ORANGE = '#A84300'
AMBER = '#8A5A00'
GRID = '#94A3B8'

# The Illustrated edition prints the figure at its column width.
WIDTH, HEIGHT = 3.42, 1.80


def main():
    here = Path(__file__).resolve().parent
    # The marked point comes from compute.py; a missing file or key raises.
    nums = json.loads(
        (here.parent / 'numbers.json').read_text(encoding='utf-8')
    )['values']

    def num(key):
        return int(nums[key]['raw'])

    x3_num, x3_den = num('t7_j6_x3_num'), num('t7_j6_x3_den')
    rank = num('t7_j6_rank_t12')

    plt.rcParams.update({'font.size': 7.0, 'axes.linewidth': 0.7,
                         'xtick.major.width': 0.6, 'ytick.major.width': 0.6,
                         'xtick.minor.width': 0.4, 'ytick.minor.width': 0.4})
    fig, ax = plt.subplots(figsize=(WIDTH, HEIGHT), dpi=300,
                           facecolor='white')
    fig.subplots_adjust(left=0.135, right=0.992, top=0.89, bottom=0.188)

    ts = np.logspace(np.log10(4.0), np.log10(100.0), 200)
    curves = (
        (7.0 * ts**2, BLUE, '-', r'$x_6=7t^2$ (on $B$)', 1.8),
        (ts**2, BLUE, '--', r'$x_0=t^2$ (on $B$)', 0.55),
        (ts, AMBER, '-', r'$x_1=t$ (unmarked)', 1.0),
        (7.0 * ts**2 / (21.0 * ts**4 - 1.0), ORANGE, '-',
         r'$x_3=7t^2/(21t^4-1)$ (marked)', 1.0),
    )
    for ys, col, ls, name, lift in curves:
        ax.loglog(ts, ys, color=col, lw=1.5, ls=ls)
        ax.text(108, lift * ys[-1], name, ha='left', va='center', fontsize=6.8,
                 color=col, bbox=dict(fc='white', ec='none', pad=0.6))
    xw_pt = float(Fraction(x3_num, x3_den))
    ax.scatter([12.0], [xw_pt], color=NAVY, s=14, zorder=6)
    ax.annotate(f'$t=12$: $x_3={x3_num}/{x3_den}$, rank ${rank}$',
                 xy=(12.0, xw_pt), xytext=(13.5, 2.2e-2), fontsize=6.8,
                 color=NAVY, va='center')
    ax.set_xlim(4, 1900)
    ax.set_ylim(1e-5, 2.5e5)
    ax.set_xticks([4, 10, 100], ['4', '10', '100'])
    ax.minorticks_off()
    ax.set_yticks([1e-4, 1e-2, 1, 1e2, 1e4])
    ax.set_xlabel('parameter $t$ (both axes logarithmic)', labelpad=1.5)
    ax.set_ylabel('diagonal entry', labelpad=2)
    ax.set_title(r'Diagonal scaling on $T_7$, $j=6$, $B=\{0,2,6\}$',
                  fontsize=7.8, fontweight='bold', color=NAVY, pad=4)

    ax.grid(axis='y', which='major', ls=':', lw=0.5, color=GRID)
    ax.set_axisbelow(True)
    ax.spines[['top', 'right']].set_visible(False)

    fig.savefig(here / 'diagonal_scaling.png', dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    main()
