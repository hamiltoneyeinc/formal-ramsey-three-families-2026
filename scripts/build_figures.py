#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures and metadata-stripped PNG proof card."""
from __future__ import annotations

import io
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np
from PIL import Image


def setup_style() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Liberation Sans", "DejaVu Sans", "Arial", "Helvetica"],
        "font.size": 8.6,
        "axes.titlesize": 9.2,
        "axes.labelsize": 8.5,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.8,
        "legend.fontsize": 6.8,
        "axes.edgecolor": "#000000",
        "axes.linewidth": 0.75,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "text.color": "#000000",
        "axes.labelcolor": "#000000",
        "xtick.color": "#000000",
        "ytick.color": "#000000",
    })


def build_fig1_c4_book(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.0, 3.1), gridspec_kw={"width_ratios": [1.22, 1.0]}
    )

    # Panel (a): C4 vs Book excess R(C_4, B_n) - n vs universal sqrt upper curve
    n_grid = np.linspace(18, 220, 400)
    univ_ub = [4 + math.isqrt(4 * int(v) + 5) for v in n_grid]
    ax1.plot(n_grid, univ_ub, color="#7a7a7a", linestyle="--", linewidth=1.0,
             label="Universal bound: n + 4 + floor(sqrt(4n+5))", zorder=2)

    # Exact values proved in this series
    ex_n = [21, 41, 66, 68, 104, 106, 148, 150, 152, 210]
    ex_r = [32, 56, 85, 87, 127, 129, 175, 177, 179, 241]
    ex_exc = [r - n for n, r in zip(ex_n, ex_r)]
    ax1.scatter(ex_n, ex_exc, s=36, marker="o", facecolors="#1b76d2", edgecolors="#000000",
                linewidths=0.65, zorder=5, label="Exact values formalized / proved (Lean / dual LRAT)")

    # New kernel-verified lower bounds
    lb_n = [35, 36, 37, 44, 45, 46]
    lb_r = [48, 49, 51, 59, 60, 61]
    lb_exc = [r - n for n, r in zip(lb_n, lb_r)]
    ax1.scatter(lb_n, lb_exc, s=32, marker="^", facecolors="#0d6e5b", edgecolors="#000000",
                linewidths=0.6, zorder=4, label="New lower bounds (Lean + dual Python)")

    # Key annotations with careful spacing
    annots = [
        (21, 11, "B21=32", (7, -2)),
        (41, 15, "B41=56", (6, -9)),
        (66, 19, "B66=85, B68=87", (-6, -15)),
        (104, 23, "B104=127, B106=129", (-4, -14)),
        (148, 27, "B148,150,152", (-14, -15)),
        (210, 31, "B210=241", (-36, -16)),
    ]
    for xn, yn, txt, ofs in annots:
        ax1.annotate(txt, (xn, yn), xytext=ofs, textcoords="offset points", fontsize=6.5, color="#102542")

    ax1.set_xlim(12, 224)
    ax1.set_ylim(8.2, 36.2)
    ax1.set_xlabel("Book pages n")
    ax1.set_ylabel("Excess R(C4, Bn) - n")
    ax1.set_title("(a) C4-Book Exact Closures & Polarity Family")
    ax1.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.95, fontsize=6.3)

    # Panel (b): R(C_4, B_21) = 32 dual-encoding cake_lpr replay (top 6 heaviest leaves)
    leaves = [
        "P3_iso_m2_L4*", "P3_e12_m1_L2", "P3_iso_m2_L2",
        "P3_e12_m1_L4", "P4_e12_m1_L6", "Other 10 leaves",
    ]
    enc1_ck = [187.357, 51.205, 26.499, 21.595, 14.120, 17.851]
    enc2_ck = [98.570, 76.371, 69.241, 22.714, 18.838, 18.858]
    y = np.arange(len(leaves))
    h = 0.36
    ax2.barh(y - h / 2, enc1_ck, height=h, color="#1b76d2", edgecolor="#000000", linewidth=0.5, label="Encoding 1 (15 leaves, 318.6s)")
    ax2.barh(y + h / 2, enc2_ck, height=h, color="#dc8969", edgecolor="#000000", linewidth=0.5, label="Encoding 2 (14+8 cubes, 304.6s)")

    for i, (v1, v2) in enumerate(zip(enc1_ck, enc2_ck)):
        ax2.text(v1 + 2.5, y[i] - h / 2, f"{v1:.1f}s", va="center", fontsize=6.3, color="#102542")
        ax2.text(v2 + 2.5, y[i] + h / 2, f"{v2:.1f}s", va="center", fontsize=6.3, color="#6b341b")

    ax2.set_yticks(y)
    ax2.set_yticklabels(leaves, fontsize=7.0)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 235)
    ax2.set_xlabel("cake_lpr verification time (s)")
    ax2.set_title("(b) Dual LRAT Check for R(C4, B21) = 32 (Digests Archived)")
    ax2.grid(axis="x", linestyle="--", linewidth=0.45, color="#cccccc")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.95, fontsize=6.2)

    fig.tight_layout(pad=0.75, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_fig2_book_oddgap6(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.0, 3.05), gridspec_kw={"width_ratios": [1.08, 1.12]}
    )

    # Panel (a): Odd Gap-6 degree-loss elimination profile at N=41 (m=7) and N=49 (m=9)
    hs = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
    # Status codes: 0=excluded by parity/prior (h=1), 1=excluded by clean_loss/odd_loss_bound, 2=excluded by spectral signature (41,h=3), 3=remaining restricted
    st41 = [0, 2, 3, 3, 3, 3, 1, 1, 1, 1]
    st49 = [0, 3, 3, 3, 3, 3, 3, 1, 1, 1]
    cmap = {0: "#cccccc", 1: "#dc8969", 2: "#1b76d2", 3: "#edf2f8"}
    edge = {0: "#666666", 1: "#000000", 2: "#000000", 3: "#102542"}

    for row_idx, (lbl, sts) in enumerate([("N=49\nB(9,15)", st49), ("N=41\nB(7,13)", st41)]):
        for j, st in enumerate(sts):
            ax1.add_patch(mpatches.Rectangle(
                (j - 0.42, row_idx - 0.34), 0.84, 0.68,
                facecolor=cmap[st], edgecolor=edge[st], linewidth=0.8
            ))
            tag = "X" if st in (0, 1, 2) else ("$D_R$\n>=76" if (row_idx == 0 and j == 1) else ("2-deg" if j == 2 else "open"))
            col = "#ffffff" if st in (1, 2) else "#102542"
            fs = 5.4 if "\n" in tag else (6.0 if len(tag) > 2 else 7.6)
            ax1.text(j, row_idx, tag, ha="center", va="center", fontsize=fs, fontweight="bold" if st == 2 else "normal", color=col)

    ax1.set_xlim(-0.6, len(hs) - 0.4)
    ax1.set_ylim(-0.6, 2.25)
    ax1.set_xticks(range(len(hs)))
    ax1.set_xticklabels([str(h) for h in hs])
    ax1.set_yticks([0, 1])
    ax1.set_yticklabels(["N=49\nB(9,15)", "N=41\nB(7,13)"], fontsize=7.6)
    ax1.set_xlabel("Odd total negative degree offset h = -T(2m+5)")
    ax1.set_title("(a) Odd Gap-6 Loss Elimination (Lean 4)")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    p_par = mpatches.Patch(facecolor="#cccccc", edgecolor="#666666", linewidth=0.7, label="Parity/prior excluded (h=1)")
    p_spec = mpatches.Patch(facecolor="#1b76d2", edgecolor="#000000", linewidth=0.7, label="Spectral signature excluded (N=41, h=3)")
    p_ener = mpatches.Patch(facecolor="#dc8969", edgecolor="#000000", linewidth=0.7, label="Clean-energy bound excluded (odd_loss_bound)")
    p_rem = mpatches.Patch(facecolor="#edf2f8", edgecolor="#102542", linewidth=0.7, label="Remaining restricted window")
    ax1.legend(handles=[p_par, p_spec, p_ener, p_rem], loc="upper center", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=5.6, ncol=1)

    # Panel (b): Exact Lean-proved Gap-5 square degree-loss windows (T(2m+4) = -2k) for m in {20, 31, 44}
    ks = list(range(0, 16))
    rows_sq = [
        ("m=44\nN=187", {1, 7, 8, 9, 13, 14}),
        ("m=31\nN=135", {5, 6, 7, 10, 11, 12}),
        ("m=20\nN=91", {3, 4, 5, 7, 8, 9}),
    ]
    for r_i, (_, allowed) in enumerate(rows_sq):
        for k in ks:
            if k == 0:
                fc, ec, tc, lbl = "#1b76d2", "#000000", "#ffffff", "0"
            elif k in allowed:
                fc, ec, tc, lbl = "#edf2f8", "#102542", "#102542", str(k)
            else:
                fc, ec, tc, lbl = "#dc8969", "#000000", "#ffffff", "X"
            ax2.add_patch(mpatches.Rectangle(
                (k - 0.42, r_i - 0.34), 0.84, 0.68, facecolor=fc, edgecolor=ec, linewidth=0.7
            ))
            ax2.text(k, r_i, lbl, ha="center", va="center", fontsize=6.0,
                     fontweight="bold" if k == 0 else "normal", color=tc)
    ax2.set_xlim(-0.6, 15.6)
    ax2.set_ylim(-0.6, 3.25)
    ax2.set_xticks(range(0, 16, 2))
    ax2.set_yticks([0, 1, 2])
    ax2.set_yticklabels(["m=44\nN=187", "m=31\nN=135", "m=20\nN=91"], fontsize=7.4)
    ax2.set_xlabel("Half-loss parameter k in T(2m+4) = -2k")
    ax2.set_title("(b) Gap-5 Square Degree-Loss Windows (Lean 4)")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    q0 = mpatches.Patch(facecolor="#1b76d2", edgecolor="#000000", linewidth=0.7, label="Regular (k=0) excluded (gap5_regular_uniform)")
    qx = mpatches.Patch(facecolor="#dc8969", edgecolor="#000000", linewidth=0.7, label="Excluded by gap5_square_degree_loss")
    qo = mpatches.Patch(facecolor="#edf2f8", edgecolor="#102542", linewidth=0.7, label="Allowed surviving k values")
    ax2.legend(handles=[q0, qx, qo], loc="upper center", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=5.9, ncol=1)

    fig.tight_layout(pad=0.75, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_fig3_classical_lifts(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.0, 3.35), gridspec_kw={"width_ratios": [1.38, 1.0]}
    )

    # Panel (a): All 14 Table 2 records (11 Tier A unconditional + 3 Tier B cited-base) vs live ramseygraphs.org (2026-12-23)
    cells = [
        "R(5,14)", "R(3,3,14)", "R(5,15)¶", "R(5,16)", "R(5,18)",
        "R(5,19)", "R(5,22)", "R(5,23)", "R(7,17)*", "R(7,22)**",
        "R(7,23)‡", "R(5,26)†", "R(7,23)†", "R(7,24)†",
    ]
    deltas = [10, 6, 12, 32, 31, 48, 84, 50, 7, 35, 3, 16, 38, 54]
    labels = [
        "+10 (>=277)", "+6 (>=277)", "+12 (>=313; +21 tbl)", "+32 (>=355)", "+31 (>=427)",
        "+48 (>=469)", "+84 (>=625)", "+50 (>=661)", "+7 (>=736)", "+35 step (>=1261)",
        "+3 dir / +8 mono", "+16 (>=717)", "+38 (>=1291)", "+54 (>=1331)",
    ]
    is_cond = [False] * 11 + [True] * 3
    cols = ["#dc8969" if c else "#1b76d2" for c in is_cond]

    y = np.arange(len(cells))
    bars = ax1.barh(y, deltas, height=0.68, color=cols, edgecolor="#000000", linewidth=0.55)
    for bar, txt in zip(bars, labels):
        ax1.text(bar.get_width() + 1.4, bar.get_y() + bar.get_height() / 2,
                 txt, va="center", ha="left", fontsize=6.1, color="#102542")

    ax1.set_yticks(y)
    ax1.set_yticklabels(cells, fontsize=6.8)
    ax1.invert_yaxis()
    ax1.set_xlim(0, 126)
    ax1.set_xlabel("Strict improvement over live ramseygraphs.org baseline")
    ax1.set_title("(a) All 14 Classical & Multicolor Records")
    ax1.grid(axis="x", linestyle="--", linewidth=0.45, color="#cccccc")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    p1 = mpatches.Patch(facecolor="#1b76d2", edgecolor="#000000", linewidth=0.55, label="Tier A: Unconditional Lean 4 (11)")
    p2 = mpatches.Patch(facecolor="#dc8969", edgecolor="#000000", linewidth=0.55, label="Tier B: Cited-base hypothesis (†, 3)")
    ax1.legend(handles=[p1, p2], loc="upper right", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=5.9)

    # Panel (b): Lean 4.33.1 pure-kernel corpus breakdown across the 3-paper series (45 modules, 70 files)
    parts = ["Part I\nC4-Book", "Part II\nBook & SRG", "Part III\nCopy Lifts"]
    mod_counts = [17, 16, 12]
    file_counts = [17, 16, 37]
    xp = np.arange(len(parts))
    w = 0.34
    b1 = ax2.bar(xp - w / 2, mod_counts, width=w, color="#102542", edgecolor="#000000", linewidth=0.6, label="Lean module dirs (45)")
    b2 = ax2.bar(xp + w / 2, file_counts, width=w, color="#0d6e5b", edgecolor="#000000", linewidth=0.6, label="Lean source files (70)")
    for b in b1:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.8, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=7.4, fontweight="bold")
    for b in b2:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.8, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=7.4, fontweight="bold")

    ax2.set_xticks(xp)
    ax2.set_xticklabels(parts, fontsize=7.6)
    ax2.set_ylim(0, 44)
    ax2.set_ylabel("Verified Lean 4.33.1 count")
    ax2.set_title("(b) Pure-Kernel Corpus (0 sorry, rc=0)")
    ax2.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper left", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=6.4)

    fig.tight_layout(pad=0.75, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_visual_proof_card(out_png: Path) -> None:
    """Create 1200x675 proof card PNG stripped of ALL PNG metadata chunks."""
    setup_style()
    fig = plt.figure(figsize=(12.0, 6.75), dpi=100, facecolor="#ffffff")
    ax = fig.add_axes([0, 0, 1, 1], facecolor="#ffffff")
    ax.set_xlim(0, 1200)
    ax.set_ylim(0, 675)
    ax.axis("off")

    # Header band
    ax.add_patch(mpatches.Rectangle((0, 560), 1200, 115, facecolor="#102542", edgecolor="none"))
    ax.text(42, 624, "Formal Ramsey Theory Across Three Families: C4-Books, Books, and Copy Lifts",
            color="#ffffff", fontsize=20.5, fontweight="bold", va="center")
    ax.text(42, 584, "45 Pure-Kernel Lean 4.33.1 Modules  |  Dual LRAT R(C4, B21) = 32  |  14 Live Ramsey Lower-Bound Records",
            color="#d9e4f5", fontsize=12.6, va="center")

    # 4 metric cards
    cards = [
        ("45", "Lean 4.33.1 Modules", "70 files, 0 sorry, leanchecker rc=0", "#1b76d2"),
        ("R=32", "Exact R(C4, B21)", "Lean tree + dual enc1/enc2 cake_lpr", "#483e8c"),
        ("d = 1", "Density-One Theorems", "FRS7 C4-Book & All-Gap Book regular", "#0d6e5b"),
        ("14", "Live World Records", "11 unconditional + 3 cited-base lifts", "#b85c38"),
    ]
    for idx, (num, title, sub, col) in enumerate(cards):
        x0 = 42 + idx * 285
        ax.add_patch(mpatches.FancyBboxPatch((x0, 404), 265, 132, boxstyle="square,pad=0",
                                             facecolor="#f7f9fc", edgecolor="#000000", linewidth=1.1))
        ax.add_patch(mpatches.Rectangle((x0, 529), 265, 7, facecolor=col, edgecolor="none"))
        ax.text(x0 + 16, 488, num, color=col, fontsize=30, fontweight="bold", va="center")
        ax.text(x0 + 16, 446, title, color="#000000", fontsize=11.5, fontweight="bold", va="center")
        ax.text(x0 + 16, 420, sub, color="#333333", fontsize=9.1, va="center")

    # 3 Part summary boxes
    boxes = [
        ("Part I: C4 vs Books (17 Modules)", [
            "- Disproves FRS 1978 q^2+q+4 for open",
            "  prime powers q>=7, q!=11 (q=4,5 prior).",
            "- q=11 iff Lift45 (c=5, c=7 excluded).",
            "- Formalized Li-Lin-Peng family + new",
            "  composite Mersenne B210=241, B3906=4033.",
            "- Exact R(C4, B21)=32 (dual cake_lpr) &",
            "  R(C4, B41)=56 + 6 new lower witnesses.",
        ], "#1b76d2"),
        ("Part II: Books & SRG (16 Modules)", [
            "- All-gap density-1 regular exclusion.",
            "- Gap-3 unconditional (m+2 non-square) &",
            "  Gap-4 unique m=66; Gap-5 mod-4 complete.",
            "- Fermat-prime & prime-pair SRG uniqueness.",
            "- Odd Gap-6: h=3 excluded at N=41; N=49",
            "  h=3 forces 76<=D_R<=136, D_R=4 mod 6.",
            "- B(3,14) caps (open) + 13 C99 2-blk UNSATs.",
        ], "#0d6e5b"),
        ("Part III: Copy Lifts (12 Modules)", [
            "- Zero-deletion odd-s 5-copy & 6-copy.",
            "- Unconditional Lean records vs RG live:",
            "  R(5,14)>=277, R(3,3,14)>=277, R(5,15)>=313,",
            "  R(5,16)>=355, R(5,18)>=427, R(5,19)>=469,",
            "  R(5,22)>=625, R(5,23)>=661, R(7,17)>=736*,",
            "  R(7,22)>=1261, R(7,23)>=1256 (mono 1261).",
            "- Cited-base: R(5,26)>=717, R(7,23/24) 1291/1331.",
            "  *First Lean proof (matches pending RG 7-17-735-1).",
        ], "#b85c38"),
    ]
    for idx, (hdr, lines, col) in enumerate(boxes):
        x0 = 42 + idx * 380
        ax.add_patch(mpatches.Rectangle((x0, 74), 358, 308, facecolor="#ffffff", edgecolor="#000000", linewidth=1.0))
        ax.add_patch(mpatches.Rectangle((x0, 375), 358, 7, facecolor=col, edgecolor="none"))
        ax.text(x0 + 14, 351, hdr, color="#102542", fontsize=11.6, fontweight="bold", va="center")
        step = 30.5 if len(lines) == 8 else 34
        for k, ln in enumerate(lines):
            fs = 8.2 if ln.strip().startswith("*") else 9.1
            fc = "#444444" if ln.strip().startswith("*") else "#000000"
            ax.text(x0 + 14, 318 - k * step, ln, color=fc, fontsize=fs, va="center")

    # Footer
    ax.add_patch(mpatches.Rectangle((0, 0), 1200, 52, facecolor="#f0f4f8", edgecolor="none"))
    ax.text(42, 26, "Christopher Hamilton (ORCID: 0009-0007-5367-8615)  |  Three-Paper Pure-Math Series & Verification Archive  |  2026-12-23",
            color="#102542", fontsize=10.2, va="center")

    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=100)
    plt.close(fig)
    buf.seek(0)
    im = Image.open(buf).convert("RGB")
    assert im.size == (1200, 675), im.size
    im.save(out_png, format="PNG", optimize=True)


def main() -> int:
    fig_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("paper/figures")
    fig_dir.mkdir(parents=True, exist_ok=True)
    build_fig1_c4_book(fig_dir / "fig1_c4_book_frontier.pdf")
    build_fig2_book_oddgap6(fig_dir / "fig2_book_srg_oddgap6.pdf")
    build_fig3_classical_lifts(fig_dir / "fig3_classical_copy_lifts.pdf")
    if len(sys.argv) > 2:
        card_out = Path(sys.argv[2])
        card_out.parent.mkdir(parents=True, exist_ok=True)
        build_visual_proof_card(card_out)
    print("FIGURES_AND_CARD_V24_BUILT_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
