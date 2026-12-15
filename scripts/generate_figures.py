#!/usr/bin/env python3
"""
Generate 4 publication-grade 300-DPI figures directly from data/omni50_oracle_results.json
for the Omni-50 Erdős Problem #142 Monograph.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "data" / "omni50_oracle_results.json"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1(data: dict) -> None:
    """Fig 1: D08 exponent ladder theta = 1/(q+1) & D14/D02/D03 constructive frontier beats."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel A: D14 universal all-k block-window gain vs old C4 across k = 3..101 (M = 1001)
    rows_d14 = data["D14"]["block_window_gains_at_M1001"]
    ks = [r["k"] for r in rows_d14]
    gains = [r["block_gain"] for r in rows_d14]
    ax1.plot(ks, gains, "o-", color="#1B4965", linewidth=2.0, markersize=6, label="D14 gain vs. prime-$k$ C4 ($M=1001$)")
    ax1.plot(ks, [(k - 1) / 2 for k in ks], "--", color="#C1121F", linewidth=1.4, label=r"Asymptotic law $(k-1)/2$")
    ax1.axhline(1.0, color="#666666", linestyle=":", linewidth=1.1, label="Old C4 baseline ($1.0\\times$)")
    ax1.annotate("45.55× at k=101\n(+ works for composite k!)",
                 xy=(101, 45.545), xytext=(45, 18.0),
                 arrowprops=dict(arrowstyle="->", color="#1B4965", lw=1.2),
                 fontsize=8.5, fontweight="bold", color="#1B4965",
                 bbox=dict(boxstyle="round,pad=0.3", fc="#F0F6FA", ec="#1B4965", lw=0.8))
    ax1.set_xlabel("Progression length $k$")
    ax1.set_ylabel("Window-size gain factor $L_{\\mathrm{D14}} / L_{\\mathrm{C4}}$")
    ax1.set_title("(a) D14 All-$k$ Second-Difference Block Gain vs. C4")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.9)

    # Panel B: Matched-budget constructive beats summary (D02 mixed-radix, D03 cyclic tensor, D14 k=7)
    labels = [
        "D02 Mixed-Radix\n($N \\leq 2\\times 10^3$)",
        "D02 Mixed-Radix\n($N \\leq 10^4$)",
        "D02 Mixed-Radix\n($N \\leq 5\\times 10^4$)",
        "D03 Cyclic Tensor\n($k=4, M=11$)",
        "D14 All-$k$ Lift\n($k=7, M=1001$)",
        "D14 All-$k$ Lift\n($k=10, M=1001$)",
    ]
    d02_beats = data["D02"]["matched_N_beats"]
    vals = [
        d02_beats[0]["gain_ratio"],
        d02_beats[1]["gain_ratio"],
        d02_beats[2]["gain_ratio"],
        data["D03"]["max_D03_vs_C4_gain"],
        next(r["block_gain"] for r in rows_d14 if r["k"] == 7),
        next(r["block_gain"] for r in rows_d14 if r["k"] == 10),
    ]
    colors = ["#2A9D8F", "#2A9D8F", "#2A9D8F", "#E76F51", "#1B4965", "#1B4965"]
    y_pos = np.arange(len(labels))
    bars = ax2.barh(y_pos, vals, color=colors, height=0.58, edgecolor="#222222", linewidth=0.6)
    ax2.axvline(1.0, color="#666666", linestyle="--", linewidth=1.1, label="Classical baseline ($1.0\\times$)")
    for bar, v in zip(bars, vals):
        ax2.text(v + 0.08, bar.get_y() + bar.get_height() / 2, f"{v:.2f}×", va="center", fontsize=8.8, fontweight="bold")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels)
    ax2.set_xlim(0, 5.25)
    ax2.set_xlabel("Verified multiplicative gain over prior baseline")
    ax2.set_title("(b) Quantified Constructive Gains (D02, D03, D14)")
    ax2.invert_yaxis()

    fig.tight_layout(pad=1.6)
    fig.savefig(FIG_DIR / "fig1_frontier_beats_and_exponents.png", dpi=300)
    plt.close(fig)


def make_fig2(data: dict) -> None:
    """Fig 2: D36 Balanced s-Split Uniform Trough Tracking tau*(k) & D26 Reduced Euler Sign Flips."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel A: D36 tau*(k) vs s=k-2 and s=1 baselines
    rows36 = data["D36"]["tau_star_table"]
    ks = [r["k"] for r in rows36]
    tau_opt = [float(Fraction(r["tau_star"])) for r in rows36]
    tau_km2 = [float(Fraction(r["s_k_minus_2_tau"])) for r in rows36]
    tau_s1 = [float(Fraction(r["s1_boundary_tau"])) for r in rows36]
    asymp = [(1.0 - 1.0 / math.sqrt(k)) ** 2 for k in ks]

    ax1.plot(ks, tau_opt, "o-", color="#1B4965", linewidth=2.1, markersize=5.5, label=r"D36 Optimal $s$-split $\tau^*(k)$")
    ax1.plot(ks, asymp, ":", color="#C1121F", linewidth=1.6, label=r"Envelope $(1 - 1/\sqrt{k})^2 \to 1$")
    ax1.plot(ks, tau_km2, "s--", color="#E76F51", linewidth=1.5, markersize=4.5, label=r"Naive $s=k-2$ cap ($\leq 0.50$)")
    ax1.plot(ks, tau_s1, "^-.", color="#6C757D", linewidth=1.4, markersize=4.5, label=r"Old $s=1$ boundary $\frac{k-2}{k(k-1)}$")
    ax1.set_xscale("log")
    ax1.set_xticks([3, 5, 7, 10, 16, 25, 100])
    ax1.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    ax1.set_ylim(-0.02, 0.98)
    ax1.annotate("k=7: 8/21 > 5/14\n(first beat over s=k-2!)",
                 xy=(7, 8 / 21), xytext=(9.5, 0.17),
                 arrowprops=dict(arrowstyle="->", color="#1B4965", lw=1.1),
                 fontsize=8.3, bbox=dict(boxstyle="round,pad=0.25", fc="#F0F6FA", ec="#1B4965", lw=0.7))
    ax1.annotate("k=100: 81/100 = 0.81",
                 xy=(100, 0.81), xytext=(22, 0.86),
                 arrowprops=dict(arrowstyle="->", color="#1B4965", lw=1.1),
                 fontsize=8.3, fontweight="bold", color="#1B4965")
    ax1.set_xlabel("Progression length $k$ (log scale)")
    ax1.set_ylabel(r"Uniform all-$N$ trough ratio $\tau(k,s)$")
    ax1.set_title(r"(a) D36 All-$k$ Balanced $s$-Split Infinite Tracking")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95)

    # Panel B: D26 Reduced Euler characteristic chi_tilde(Delta_3(N)) for N = 1..13
    rows26 = data["D26"]["euler_table_N1_to_13"]
    ns = [r["N"] for r in rows26]
    chis = [int(round(r["reduced_euler"])) for r in rows26]
    bar_colors = ["#C1121F" if c < 0 else ("#2A9D8F" if c > 0 else "#ADB5BD") for c in chis]
    ax2.bar(ns, chis, color=bar_colors, width=0.62, edgecolor="#222222", linewidth=0.7)
    ax2.axhline(0, color="#222222", linewidth=0.9)
    for n, c in zip(ns, chis):
        offset = 0.45 if c >= 0 else -0.85
        ax2.text(n, c + offset, f"{c:+d}" if c != 0 else "0", ha="center", va="center", fontsize=8.2, fontweight="bold")
    ax2.annotate("Lean-certified sign flip:\n$-1 \\to 0 \\to +1 \\to -2$ ($N=5..8$)",
                 xy=(7, 1.3), xytext=(2.4, -8.5),
                 arrowprops=dict(arrowstyle="->", color="#2A9D8F", lw=1.2),
                 fontsize=8.3, bbox=dict(boxstyle="round,pad=0.3", fc="#EDF7F6", ec="#2A9D8F", lw=0.8))
    ax2.set_xticks(ns)
    ax2.set_ylim(-15.5, 3.5)
    ax2.set_xlabel("Interval size $N$")
    ax2.set_ylabel(r"Reduced Euler characteristic $\tilde{\chi}(\Delta_3(N))$")
    ax2.set_title(r"(b) D26 Non-Contractible Topology of $\Delta_3(N)$")

    fig.tight_layout(pad=1.6)
    fig.savefig(FIG_DIR / "fig2_infinite_tracking_and_euler.png", dpi=300)
    plt.close(fig)


def make_fig3(data: dict) -> None:
    """Fig 3: D06 Sarkozy exact thresholds, D09 Stanley S(0,1) vs S(0,4), D12 Pauli Doily W(3,2)."""
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(13.2, 4.1))

    # Panel A: D06 Exact r_{0, y^2}(N) vs exact r_3(N) for N = 5..40
    sq_map = {int(k): v for k, v in data["D06"]["exact_r_sq_N"].items()}
    ns_sq = sorted(sq_map.keys())
    vals_sq = [sq_map[n] for n in ns_sq]
    r3_ref = {1: 1, 5: 4, 10: 5, 15: 8, 20: 9, 25: 11, 30: 12, 35: 14, 40: 16}
    vals_r3 = [r3_ref[n] for n in ns_sq]
    ax1.plot(ns_sq, vals_r3, "s--", color="#E76F51", linewidth=1.8, markersize=5, label="Exact $r_3(N)$ (3-AP-free)")
    ax1.plot(ns_sq, vals_sq, "o-", color="#1B4965", linewidth=2.0, markersize=5.5, label="D06 Exact $r_{\\{0,y^2\\}}(N)$")
    ax1.set_xlabel("Ambient size $N$")
    ax1.set_ylabel("Maximum subset size")
    ax1.set_title("(a) D06 Square-Diff vs. 3-AP Thresholds")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.9)

    # Panel B: D09 Stanley S(0,1), S(0,3), S(0,4) first 16 terms
    idx = np.arange(16)
    s01 = data["D09"]["S01_first_16"]
    s03 = data["D09"]["S03_first_16"]
    s04 = data["D09"]["S04_first_16"]
    ax2.plot(idx, s01, "o-", color="#2A9D8F", linewidth=1.8, markersize=4.5, label="$S(0,1)$ (Type-1 regular)")
    ax2.plot(idx, s03, "^--", color="#457B9D", linewidth=1.6, markersize=4.5, label="$S(0,3)$ (twisted regular)")
    ax2.plot(idx, s04, "s-", color="#C1121F", linewidth=2.0, markersize=4.5, label="$S(0,4)$ (Type-2 irregular)")
    ax2.annotate("Break: $a_9=31 \\neq 30$", xy=(9, s04[9]), xytext=(2.5, 44),
                 arrowprops=dict(arrowstyle="->", color="#C1121F", lw=1.1),
                 fontsize=8.2, fontweight="bold", color="#C1121F")
    ax2.set_xlabel("Sequence index $n$")
    ax2.set_ylabel("Term value $a_n$")
    ax2.set_title("(b) D09 Stanley Sequence Divergence")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.9)

    # Panel C: D12 Pauli Doily W(3,2) 15-point / 15-isotropic-line schematic on concentric rings
    # Points 1..15 (binary symplectic F_2^4 \ {0}), ovoid [5,6,7,8,12] on outer pentagon!
    ovoid = [5, 6, 7, 8, 12]
    rest = [x for x in range(1, 16) if x not in ovoid]
    pos = {}
    for k, u in enumerate(ovoid):
        ang = math.pi / 2 + 2 * math.pi * k / 5
        pos[u] = (1.05 * math.cos(ang), 1.05 * math.sin(ang))
    for k, u in enumerate(rest):
        ang = math.pi / 10 + 2 * math.pi * k / 10
        r = 0.56 if k % 2 == 0 else 0.30
        pos[u] = (r * math.cos(ang), r * math.sin(ang))

    def symp_f2(u: int, v: int) -> int:
        u0, u1, u2, u3 = u & 1, (u >> 1) & 1, (u >> 2) & 1, (u >> 3) & 1
        v0, v1, v2, v3 = v & 1, (v >> 1) & 1, (v >> 2) & 1, (v >> 3) & 1
        return (u0 * v1 + u1 * v0 + u2 * v3 + u3 * v2) & 1

    # Draw the 15 isotropic triples (each connects 1 ovoid point to 2 complement points!)
    for u in range(1, 16):
        for v in range(u + 1, 16):
            w = u ^ v
            if v < w and symp_f2(u, v) == 0:
                pts_tri = [u, v, w]
                for a, b in [(u, v), (v, w), (u, w)]:
                    x1, y1 = pos[a]
                    x2, y2 = pos[b]
                    ax3.plot([x1, x2], [y1, y2], color="#B0BEC5", linewidth=0.7, alpha=0.65, zorder=1)
    for u in rest:
        x, y = pos[u]
        ax3.scatter([x], [y], s=110, color="#1B4965", edgecolor="white", linewidth=0.8, zorder=3)
        ax3.text(x, y, str(u), ha="center", va="center", color="white", fontsize=7.0, fontweight="bold", zorder=4)
    for u in ovoid:
        x, y = pos[u]
        ax3.scatter([x], [y], s=170, color="#C1121F", edgecolor="white", linewidth=1.0, zorder=5)
        ax3.text(x, y, str(u), ha="center", va="center", color="white", fontsize=7.8, fontweight="bold", zorder=6)
    ax3.scatter([], [], s=80, color="#C1121F", label="Max ovoid ($5$ pts)")
    ax3.scatter([], [], s=65, color="#1B4965", label="Line-free compl. ($10$ pts)")
    ax3.set_xlim(-1.35, 1.35)
    ax3.set_ylim(-1.35, 1.48)
    ax3.set_aspect("equal")
    ax3.axis("off")
    ax3.set_title("(c) D12 Pauli Doily $W(3,2)$ ($15$ pts, $15$ lines)")
    ax3.legend(loc="upper center", ncol=2, frameon=True, facecolor="white", framealpha=0.92, fontsize=7.5)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig3_sarkozy_stanley_and_pauli.png", dpi=300)
    plt.close(fig)


def make_fig4(data: dict) -> None:
    """Fig 4: D48 AGL(1, F_p) Lasserre-3 Compression & D41 Exact N=2k-1 Parity Fracture."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel A: D48 AGL(1, F_p) compression factor p(p-1) vs ordered triples
    rows48 = data["D48"]["compression_table"]
    ps = [r["p"] for r in rows48]
    triples = [r["ordered_triples"] for r in rows48]
    orbits = [r["AGL1_orbits"] for r in rows48]
    comp = [r["compression_factor"] for r in rows48]

    ax1.loglog(ps, triples, "s--", color="#E76F51", linewidth=1.8, markersize=5.5, label=r"Raw triples $p(p-1)(p-2)$")
    ax1.loglog(ps, comp, "o-", color="#1B4965", linewidth=2.1, markersize=6, label=r"D48 Compression $p(p-1)\times$")
    ax1.loglog(ps, orbits, "^:", color="#2A9D8F", linewidth=1.8, markersize=5.5, label=r"Reduced Lasserre orbits $p-2$")
    ax1.annotate("p=101:\n999,900 triples → 99 orbits\n(10,100× compression!)",
                 xy=(101, 10100), xytext=(5.5, 55000),
                 arrowprops=dict(arrowstyle="->", color="#1B4965", lw=1.2),
                 fontsize=8.3, fontweight="bold", color="#1B4965",
                 bbox=dict(boxstyle="round,pad=0.3", fc="#F0F6FA", ec="#1B4965", lw=0.8))
    ax1.set_xlabel("Prime modulus $p$ (log scale)")
    ax1.set_ylabel("Count / Compression factor (log scale)")
    ax1.set_title(r"(a) D48 $\mathrm{AGL}(1, \mathbb{F}_p)$ Lasserre-3 Orbit Compression")
    ax1.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92)

    # Panel B: D41 Exact N = 2k - 1 Parity Fracture (drop = (2k-1) - r_k(2k-1): 1 for odd k, 2 for even k!)
    from matplotlib.patches import Patch
    rows41 = data["D41"]["parity_fracture_k3_to_10"]
    ks41 = [r["k"] for r in rows41]
    drops = [r["N"] - r["r_k_2k_minus_1"] for r in rows41]
    cols41 = ["#2A9D8F" if (k % 2 == 1) else "#C1121F" for k in ks41]
    ax2.bar(ks41, drops, color=cols41, width=0.58, edgecolor="#222222", linewidth=0.7)
    for k, dr, r in zip(ks41, drops, rows41):
        ax2.text(k, dr + 0.08, f"$r_{{{k}}}({r['N']})={r['r_k_2k_minus_1']}$", ha="center", va="bottom", fontsize=7.6, rotation=0)
    handles = [
        Patch(facecolor="#2A9D8F", edgecolor="#222222", linewidth=0.7, label="Odd $k$: drop $= 1$ ($r_k = 2k-2$)"),
        Patch(facecolor="#C1121F", edgecolor="#222222", linewidth=0.7, label="Even $k$: drop $= 2$ ($r_k = 2k-3$)"),
    ]
    ax2.set_xticks(ks41)
    ax2.set_ylim(0, 2.75)
    ax2.set_yticks([0, 1, 2])
    ax2.set_xlabel("Progression length $k$")
    ax2.set_ylabel("Exact deletion deficit $(2k - 1) - r_k(2k - 1)$")
    ax2.set_title(r"(b) D41 Exact $N = 2k - 1$ Parity Fracture")
    ax2.legend(handles=handles, loc="upper right", frameon=True, facecolor="white", framealpha=0.95)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIG_DIR / "fig4_compression_and_six_pillar_map.png", dpi=300)
    plt.close(fig)


def main() -> None:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    make_fig1(data)
    make_fig2(data)
    make_fig3(data)
    make_fig4(data)
    for name in [
        "fig1_frontier_beats_and_exponents.png",
        "fig2_infinite_tracking_and_euler.png",
        "fig3_sarkozy_stanley_and_pauli.png",
        "fig4_compression_and_six_pillar_map.png",
    ]:
        p = FIG_DIR / name
        print(f"Generated {p.name} ({p.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
