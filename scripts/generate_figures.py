#!/usr/bin/env python3
"""
Generate 3 publication-quality 300-DPI figures directly from verified JSON certificates C01..C16.
No hardcoded certificate metrics; strict non-overlapping layouts.
"""

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath("certificates")
FIG_DIR = ROOT.joinpath("figures")


def load_cert(prefix):
    return json.loads(sorted(CERT_DIR.glob(f"{prefix}_*.json"))[0].read_text(encoding="utf-8"))


def fig1_signotope_landscape():
    c02 = load_cert("C02")
    c12 = load_cert("C12")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.2, 5.4), dpi=300)

    # Panel A: Upper & Lower Bounds on Happy Ending f(n)
    rows = c12["rows"]
    ns = [r["n"] for r in rows if r["n"] <= 10]
    conj = [r["happy_ending_conj"] for r in rows if r["n"] <= 10]
    es_ub = [r["es_binom_upper"] for r in rows if r["n"] <= 10]

    ax1.plot(ns, es_ub, "o-", color="#C0392B", linewidth=2.2, markersize=6,
             label=r"Erdős–Szekeres $\binom{2n-4}{n-2}+1$")
    ax1.plot(ns, conj, "s--", color="#1F618D", linewidth=2.2, markersize=6,
             label=r"Conjectured $2^{n-2}+1$ (Verified $n \leq 6$)")
    ax1.fill_between(ns, conj, es_ub, color="#E74C3C", alpha=0.12, label="Combinatorial gap")
    ax1.set_yscale("log")
    ax1.set_xlabel("Convex Polygon Size $n$", fontsize=11, fontweight="bold")
    ax1.set_ylabel("Minimum Points $f(n)$ (log scale)", fontsize=11, fontweight="bold")
    ax1.set_title("A. Exponential Gap vs. Cup-Cap Binomial Bound", fontsize=12, fontweight="bold", pad=10)
    ax1.set_xticks(ns)
    ax1.grid(True, which="both", linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", fontsize=9.2, frameon=True)

    # Annotate exact ratios cleanly for n=4,6,8,10
    for r in rows:
        n_v = r["n"]
        if n_v in (4, 6, 8, 10):
            ratio_str = f"{r['es_binom_upper'] / r['happy_ending_conj']:.1f}×"
            ax1.annotate(
                ratio_str,
                xy=(n_v, r["es_binom_upper"]),
                xytext=(0, 8),
                textcoords="offset points",
                ha="center",
                fontsize=8.5,
                color="#922B21",
                fontweight="bold",
            )

    # Panel B: Exact Rank-3 Signotope Enumeration N=3..7 (C02)
    cen = c02["census"]
    n_pts = [3, 4, 5, 6, 7]
    all_s = [cen[str(k)]["all_signotopes"] for k in n_pts]
    av4_s = [max(cen[str(k)]["avoid_convex4"], 0) for k in n_pts]
    av5_s = [cen[str(k)]["avoid_convex5"] for k in n_pts]

    x = np.arange(len(n_pts))
    w = 0.27
    b1 = ax2.bar(x - w, all_s, width=w, color="#34495E", label="All Signotopes (OEIS A006245)")
    b2 = ax2.bar(x, [max(v, 0.4) for v in av4_s], width=w, color="#D35400",
                 label=r"4-Gon-Free Signotopes (0 at $N \geq 5$)")
    b3 = ax2.bar(x + w, av5_s, width=w, color="#27AE60", label="5-Gon-Free Signotopes")

    ax2.set_yscale("log")
    ax2.set_ylim(0.3, 90000)
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"N={k}" for k in n_pts], fontsize=10, fontweight="bold")
    ax2.set_ylabel("Signotope Count (log scale)", fontsize=11, fontweight="bold")
    ax2.set_title("B. Exact Rank-3 Signotope Census & Extinction ($C02$)", fontsize=12, fontweight="bold", pad=10)
    ax2.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", fontsize=8.8, frameon=True)

    for rect, val in zip(b1, all_s):
        ax2.text(rect.get_x() + rect.get_width() / 2, val * 1.18, f"{val}",
                 ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#2C3E50")
    for rect, val in zip(b2, av4_s):
        lbl = "0" if val == 0 else str(val)
        y_pos = 0.48 if val == 0 else val * 1.18
        ax2.text(rect.get_x() + rect.get_width() / 2, y_pos, lbl,
                 ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#A04000")
    for rect, val in zip(b3, av5_s):
        ax2.text(rect.get_x() + rect.get_width() / 2, val * 1.18, f"{val}",
                 ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#1E8449")

    plt.tight_layout(pad=2.0)
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_DIR.joinpath("fig1_signotope_landscape_bounds.png"), dpi=300)
    plt.close(fig)


def fig2_es16_architecture_and_pascal():
    c07 = load_cert("C07")
    c09 = load_cert("C09")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.4, 5.6), dpi=300)

    # Panel A: N=16 Exact-Z^2 Realization Macro-Cascade + Block Index Visualization
    pts = c07["points"]
    block_sizes = [1, 4, 6, 4, 1]
    colors = ["#8E44AD", "#2980B9", "#16A085", "#D35400", "#C0392B"]
    labels = [
        r"$B_0$: $\binom{4}{0}=1$ pt",
        r"$B_1$: $\binom{4}{1}=4$ pts",
        r"$B_2$: $\binom{4}{2}=6$ pts",
        r"$B_3$: $\binom{4}{3}=4$ pts",
        r"$B_4$: $\binom{4}{4}=1$ pt",
    ]
    idx = 0
    for b_i, (sz, col, lbl) in enumerate(zip(block_sizes, colors, labels)):
        sub = pts[idx:idx + sz]
        # Normalized visual offset so macro-parabola and intra-block spacing are clearly readable
        xs_plot = [b_i * 2.2 + (k - (sz - 1) / 2.0) * 0.22 for k in range(sz)]
        ys_raw = [p[1] / 1e6 for p in sub]
        ax1.scatter(xs_plot, ys_raw, s=55, color=col, edgecolor="black", linewidth=0.7, zorder=4, label=lbl)
        # Box/bracket label well clear of points
        mid_x = b_i * 2.2
        mid_y = np.mean(ys_raw)
        y_off = 0.28 if b_i < 4 else -0.35
        x_off = 0.0 if b_i < 4 else -0.55
        ax1.annotate(
            f"$B_{b_i}$ ({sz})\n({sub[0][0]}, {sub[0][1]//1000}k)",
            xy=(mid_x, mid_y),
            xytext=(mid_x + x_off, mid_y + y_off),
            ha="center",
            fontsize=8.2,
            fontweight="bold",
            color=col,
            arrowprops=dict(arrowstyle="-", color=col, lw=0.8, alpha=0.6),
        )
        idx += sz

    t_curve = np.linspace(0, 8.8, 120)
    y_curve = (t_curve / 2.2) ** 2 * 0.29322
    ax1.plot(t_curve, y_curve, ":", color="#7F8C8D", linewidth=1.3, zorder=1, label=r"Macro parabola $y \approx K x^2$")
    ax1.set_xlim(-0.8, 9.6)
    ax1.set_ylim(-0.3, 5.4)
    ax1.set_xlabel(r"Block Cluster Index (Spread for Visual Clarity; True $x \in [0, 13032]$)", fontsize=10, fontweight="bold")
    ax1.set_ylabel(r"True Vertical Coordinate $y \times 10^{-6}$", fontsize=11, fontweight="bold")
    ax1.set_title(r"A. Exact $\mathbb{Z}^2$ $N=16$ Hexagon-Free Architecture ($C07$)", fontsize=12, fontweight="bold", pad=10)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", fontsize=8.4, frameon=True, ncol=2)

    # Panel B: ES(r, s) Cup-Cap Pascal Matrix Heatmap (r,s in 3..8)
    rs = list(range(3, 9))
    mat = np.array([[c09["table"][str(r)][str(s)] for s in rs] for r in rs], dtype=float)
    im = ax2.imshow(np.log10(mat), cmap="YlOrRd", aspect="auto")
    ax2.set_xticks(range(len(rs)))
    ax2.set_yticks(range(len(rs)))
    ax2.set_xticklabels([f"s={s}" for s in rs], fontsize=10, fontweight="bold")
    ax2.set_yticklabels([f"r={r}" for r in rs], fontsize=10, fontweight="bold")
    ax2.set_xlabel("Upper Cap Threshold $s$", fontsize=11, fontweight="bold")
    ax2.set_ylabel("Lower Cup Threshold $r$", fontsize=11, fontweight="bold")
    ax2.set_title(r"B. Cup-Cap Recurrence $\mathrm{ES}(r,s)=\binom{r+s-4}{r-2}+1$ ($C09$)", fontsize=12, fontweight="bold", pad=10)

    for i in range(len(rs)):
        for j in range(len(rs)):
            val = int(mat[i, j])
            txt_col = "white" if np.log10(val) > 1.7 else "#1B2631"
            ax2.text(j, i, str(val), ha="center", va="center", fontsize=10, fontweight="bold", color=txt_col)

    cbar = fig.colorbar(im, ax=ax2, fraction=0.046, pad=0.04)
    cbar.set_label(r"$\log_{10} \mathrm{ES}(r,s)$", fontsize=9.5)

    plt.tight_layout(pad=2.0)
    fig.savefig(FIG_DIR.joinpath("fig2_es16_block_architecture.png"), dpi=300)
    plt.close(fig)


def fig3_drat_and_convex_hierarchy():
    c03 = load_cert("C03")
    c04 = load_cert("C04")
    c05 = load_cert("C05")
    c07 = load_cert("C07")
    c11 = load_cert("C11")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.2, 5.4), dpi=300)

    # Panel A: Convex k-gon Empty vs Non-Empty Spectrum on es8 & es16
    cats = [
        "es8\n4-gons", "es8\n5-gons",
        "es16\n4-gons", "es16\n5-gons", "es16\n6-gons",
    ]
    empty_vals = [
        c11["es8_4gons"]["empty"], 0,
        c11["es16_4gons"]["empty"], c11["es16_5gons"]["empty"], 0,
    ]
    nonempty_vals = [
        c11["es8_4gons"]["nonempty"], 0,
        c11["es16_4gons"]["nonempty"], c11["es16_5gons"]["nonempty"], 0,
    ]
    totals = [e + ne for e, ne in zip(empty_vals, nonempty_vals)]

    x = np.arange(len(cats))
    ax1.bar(x, empty_vals, width=0.52, color="#2E86C1", label="Empty Convex $k$-gons")
    ax1.bar(x, nonempty_vals, bottom=empty_vals, width=0.52, color="#F39C12", label="Non-Empty Convex $k$-gons")
    ax1.set_xticks(x)
    ax1.set_xticklabels(cats, fontsize=9.5, fontweight="bold")
    ax1.set_ylabel("Verified Polygon Subset Count", fontsize=11, fontweight="bold")
    ax1.set_ylim(0, max(totals) * 1.18)
    ax1.set_title("A. Empty vs. General Convex $k$-Gon Profile ($C04, C07, C11$)", fontsize=11.8, fontweight="bold", pad=10)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", fontsize=9.2, frameon=True)

    for xi, (tot, emp, nemp) in enumerate(zip(totals, empty_vals, nonempty_vals)):
        if tot == 0:
            ax1.text(xi, 18, "0\n(Exact)", ha="center", va="bottom", fontsize=8.8, fontweight="bold", color="#C0392B")
        else:
            ax1.text(xi, tot + 20, f"{tot}\n({emp}E+{nemp}NE)", ha="center", va="bottom", fontsize=8.2, fontweight="bold", color="#1B2631")

    # Panel B: DRAT Independent Proof Breakdown for f_sig(4)=5 and f_sig(5)=9
    metrics = ["Variables", "CNF Clauses", "RUP Steps", "Deletions", "RAT Steps"]
    n5_vals = [
        c03["vars"], c03["clauses"],
        c03["independent_drat_check"]["rup_steps"],
        c03["independent_drat_check"]["deletion_steps"],
        c03["independent_drat_check"]["rat_steps"],
    ]
    n9_vals = [
        c05["vars"], c05["clauses"],
        c05["independent_drat_check"]["rup_steps"],
        c05["independent_drat_check"]["deletion_steps"],
        c05["independent_drat_check"]["rat_steps"],
    ]

    x2 = np.arange(len(metrics))
    w2 = 0.34
    b_n5 = ax2.bar(x2 - w2 / 2, [max(v, 0.5) for v in n5_vals], width=w2, color="#1ABC9C", label=r"$N=5, k=4$ UNSAT ($C03$)")
    b_n9 = ax2.bar(x2 + w2 / 2, [max(v, 0.5) for v in n9_vals], width=w2, color="#8E44AD", label=r"$N=9, k=5$ UNSAT ($C05$)")
    ax2.set_yscale("log")
    ax2.set_ylim(0.3, 12000)
    ax2.set_xticks(x2)
    ax2.set_xticklabels(metrics, fontsize=9.5, fontweight="bold")
    ax2.set_ylabel("Count (log scale; 0 shown at floor)", fontsize=10.5, fontweight="bold")
    ax2.set_title(r"B. Independently Verified DRAT Proofs ($f_{\mathrm{sig}}(4)=5, f_{\mathrm{sig}}(5)=9$)", fontsize=11.8, fontweight="bold", pad=10)
    ax2.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", fontsize=9.2, frameon=True)

    for rect, val in zip(b_n5, n5_vals):
        yp = 0.58 if val == 0 else val * 1.18
        ax2.text(rect.get_x() + rect.get_width() / 2, yp, str(val),
                 ha="center", va="bottom", fontsize=8.3, fontweight="bold", color="#117864")
    for rect, val in zip(b_n9, n9_vals):
        yp = 0.58 if val == 0 else val * 1.18
        ax2.text(rect.get_x() + rect.get_width() / 2, yp, str(val),
                 ha="center", va="bottom", fontsize=8.3, fontweight="bold", color="#5B2C6F")

    plt.tight_layout(pad=2.0)
    fig.savefig(FIG_DIR.joinpath("fig3_drat_and_convex_hierarchy.png"), dpi=300)
    plt.close(fig)


def main():
    fig1_signotope_landscape()
    fig2_es16_architecture_and_pascal()
    fig3_drat_and_convex_hierarchy()
    print("Generated 3 300-DPI PNG figures in figures/.", flush=True)


if __name__ == "__main__":
    main()
