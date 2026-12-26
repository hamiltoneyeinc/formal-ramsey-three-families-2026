#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures and metadata-stripped PNG proof card (v1.2.0)."""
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
        "font.family": "sans-serif", "font.sans-serif": ["Liberation Sans", "DejaVu Sans", "Arial", "Helvetica"],
        "font.size": 8.6, "axes.titlesize": 9.2, "axes.labelsize": 8.5, "xtick.labelsize": 7.8, "ytick.labelsize": 7.8,
        "legend.fontsize": 6.6, "axes.edgecolor": "#000000", "axes.linewidth": 0.75, "pdf.fonttype": 42, "ps.fonttype": 42,
        "text.color": "#000000", "axes.labelcolor": "#000000", "xtick.color": "#000000", "ytick.color": "#000000",
    })


def build_fig1_c4_book(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.05, 3.15), gridspec_kw={"width_ratios": [1.26, 1.0]})
    n_grid = np.linspace(18, 220, 400)
    univ_ub = [4 + math.isqrt(4 * int(v) + 5) for v in n_grid]
    ax1.plot(n_grid, univ_ub, color="#7a7a7a", linestyle="--", linewidth=1.0, label="Excess upper curve: 4 + floor(sqrt(4n+5))", zorder=2)

    ex_n, ex_r = [21, 41, 66, 68, 104, 106, 148, 150, 152], [32, 56, 85, 87, 127, 129, 175, 177, 179]
    ax1.scatter(ex_n, [r - n for n, r in zip(ex_n, ex_r)], s=30, marker="o", facecolors="#1b76d2", edgecolors="#000000", linewidths=0.6, zorder=4, label="Confirmed / formalized exact (Boza / LiLP / Lean)")

    new_n, new_r = [72, 110, 156, 210], [91, 133, 183, 241]
    ax1.scatter(new_n, [r - n for n, r in zip(new_n, new_r)], s=44, marker="D", facecolors="#0d6e5b", edgecolors="#000000", linewidths=0.75, zorder=6, label="New exact closures (C4OddBooks / Mersenne)")

    lb_n, lb_r = [35, 36, 37, 44, 45, 46], [48, 49, 51, 59, 60, 61]
    ax1.scatter(lb_n, [r - n for n, r in zip(lb_n, lb_r)], s=26, marker="^", facecolors="#dc8969", edgecolors="#000000", linewidths=0.55, zorder=4, label="Verified lower-bound witnesses (4 tie, 2 weaker)")

    annots = [
        (21, 11, "B21=32*", (7, -2)),
        (41, 15, "B41=56*", (6, -9)),
        (72, 19, "B72=91", (5, -10)),
        (110, 23, "B110=133", (5, -10)),
        (156, 27, "B156=183", (5, -10)),
        (210, 31, "B210=241", (-38, -16)),
    ]
    for xn, yn, txt, ofs in annots:
        col = "#0d6e5b" if not txt.endswith("*") else "#102542"
        fw = "bold" if not txt.endswith("*") else "normal"
        ax1.annotate(txt, (xn, yn), xytext=ofs, textcoords="offset points", fontsize=6.4, color=col, fontweight=fw)

    ax1.set_xlim(12, 224)
    ax1.set_ylim(8.2, 37.5)
    ax1.set_xlabel("Book pages n")
    ax1.set_ylabel("Excess R(C4, Bn) - n")
    ax1.set_title("(a) C4-Book Exact Closures & Witnesses")
    ax1.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.95, fontsize=5.8)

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
    ax2.set_title("(b) Dual Encodings Confirming B21 = 32")
    ax2.grid(axis="x", linestyle="--", linewidth=0.45, color="#cccccc")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", frameon=True, facecolor="#ffffff", edgecolor="#000000", framealpha=0.95, fontsize=6.1)

    fig.tight_layout(pad=0.75, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_fig2_book_oddgap6(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.0, 3.05), gridspec_kw={"width_ratios": [1.08, 1.12]}
    )

    hs = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
    st41 = [0, 2, 3, 3, 3, 3, 1, 1, 1, 1]
    st49 = [0, 3, 3, 3, 3, 3, 3, 1, 1, 1]
    cmap = {0: "#cccccc", 1: "#dc8969", 2: "#1b76d2", 3: "#edf2f8"}
    edge = {0: "#666666", 1: "#000000", 2: "#000000", 3: "#102542"}

    for row_idx, (_, sts) in enumerate([("N=49\nB(9,15)", st49), ("N=41\nB(7,13)", st41)]):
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
    qo = mpatches.Patch(facecolor="#edf2f8", edgecolor="#102542", linewidth=0.7, label="Values remaining after these exclusions")
    ax2.legend(handles=[q0, qx, qo], loc="upper center", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=5.8, ncol=1)

    fig.tight_layout(pad=0.75, w_pad=1.2)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)


def build_fig3_classical_lifts(out_pdf: Path) -> None:
    setup_style()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.0, 3.15), gridspec_kw={"width_ratios": [1.32, 1.0]}
    )

    cats = [
        "Selected\nformalizations",
        "Beyond-table\nBeisel lifts",
        "Disclosed tied /\ndominated",
        "All Part III\ntheorems",
    ]
    uncond = [11, 10, 12, 33]
    cond = [3, 3, 8, 14]
    x = np.arange(len(cats))
    w = 0.34
    b1 = ax1.bar(x - w / 2, uncond, width=w, color="#1b76d2", edgecolor="#000000", linewidth=0.6,
                 label="Unconditional pure-kernel Lean 4 (33)")
    b2 = ax1.bar(x + w / 2, cond, width=w, color="#dc8969", edgecolor="#000000", linewidth=0.6,
                 label="Conditional cited-base Lean 4 (14)")

    for b in b1:
        ax1.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.7, f"{int(b.get_height())}",
                 ha="center", va="bottom", fontsize=7.3, fontweight="bold", color="#102542")
    for b in b2:
        ax1.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.7, f"{int(b.get_height())}",
                 ha="center", va="bottom", fontsize=7.3, fontweight="bold", color="#6b341b")

    ax1.set_xticks(x)
    ax1.set_xticklabels(cats, fontsize=7.0)
    ax1.set_ylim(0, 41)
    ax1.set_ylabel("Lean 4 theorem conjuncts")
    ax1.set_title("(a) Part III Lean Formalization Inventory (47 Total)")
    ax1.grid(axis="y", linestyle="--", linewidth=0.45, color="#cccccc")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", frameon=True, facecolor="#ffffff", edgecolor="#000000", fontsize=6.1)
    ax1.text(
        0.02, 0.69,
        "0 new numerical records claimed;\n6 selected first-formal candidates\nin pure-kernel Lean 4 (Dec 23, 2026)",
        transform=ax1.transAxes, fontsize=5.6, color="#222222",
        bbox=dict(boxstyle="square,pad=0.35", facecolor="#f7f9fc", edgecolor="#888888", linewidth=0.6),
    )

    parts = ["Part I\nC4-Book", "Part II\nBook & SRG", "Part III\nCopy Lifts"]
    mod_counts = [17, 16, 12]
    file_counts = [17, 16, 37]
    xp = np.arange(len(parts))
    b3 = ax2.bar(xp - w / 2, mod_counts, width=w, color="#102542", edgecolor="#000000", linewidth=0.6, label="Lean module dirs (45)")
    b4 = ax2.bar(xp + w / 2, file_counts, width=w, color="#0d6e5b", edgecolor="#000000", linewidth=0.6, label="Lean source files (70)")
    for b in b3:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.8, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=7.4, fontweight="bold")
    for b in b4:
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
    """Create 1200x675 proof card PNG stripped of ALL PNG metadata chunks (v1.2.0)."""
    setup_style()
    fig = plt.figure(figsize=(12.0, 6.75), dpi=100, facecolor="#ffffff")
    ax = fig.add_axes([0, 0, 1, 1], facecolor="#ffffff")
    ax.set_xlim(0, 1200)
    ax.set_ylim(0, 675)
    ax.axis("off")

    ax.add_patch(mpatches.Rectangle((0, 560), 1200, 115, facecolor="#102542", edgecolor="none"))
    ax.text(42, 624, "Formal Ramsey Theory Across Three Families: C4-Books, Books, and Copy Lifts",
            color="#ffffff", fontsize=20.5, fontweight="bold", va="center")
    ax.text(42, 584, "45 Pure-Kernel Lean 4.33.1 Modules  |  New Odd sub0/sub1 C4-Book Families  |  Full Boza & Prior-Art Reconciliation (v1.2.0)",
            color="#d9e4f5", fontsize=11.4, va="center")

    cards = [
        ("45", "Lean 4.33.1 Modules", "79 Lean files, rc=0, 0 sorry", "#1b76d2"),
        ("sub1", "New Odd Infinite Family", "Odd q>=9: B71=90, B109=132, B155=182", "#0d6e5b"),
        ("9..189", "Uncovered Odd sub0 Gap", "B72=91, B110=133, B156=183 + B210=241", "#483e8c"),
        ("47", "Copy-Lift Lean Bounds", "33 uncond. + 14 cond. (0 new records)", "#b85c38"),
    ]
    for idx, (num, title, sub, col) in enumerate(cards):
        x0 = 42 + idx * 285
        ax.add_patch(mpatches.FancyBboxPatch((x0, 404), 265, 132, boxstyle="square,pad=0",
                                             facecolor="#f7f9fc", edgecolor="#000000", linewidth=1.1))
        ax.add_patch(mpatches.Rectangle((x0, 529), 265, 7, facecolor=col, edgecolor="none"))
        ax.text(x0 + 16, 488, num, color=col, fontsize=27, fontweight="bold", va="center")
        ax.text(x0 + 16, 446, title, color="#000000", fontsize=11.2, fontweight="bold", va="center")
        ax.text(x0 + 16, 420, sub, color="#333333", fontsize=8.3, va="center")

    boxes = [
        ("Part I: C4 vs Books (17 Modules)", [
            "- NEW C4OddBooks sub1 (odd q>=9): B71=90,",
            "  B109=132, B155=182 (w/ ZhaCC3 + Boza).",
            "- NEW C4OddBooks sub0 (odd 9<=q<=189):",
            "  B72=91, B110=133, B156=183 + 41 prime pow.",
            "- NEW Mersenne q in {15,31,63,127}:",
            "  B210=241, B3906=4033 (Furedi gap).",
            "- NEW infinite uncovered EvenT4 complement.",
            "- Confirms Boza B21=32, B41=56 (4 tie/2 weaker);",
            "  credits Boza, Furedi, Firke, Chen-Zhong.",
        ], "#1b76d2"),
        ("Part II: Books & SRG (16 Modules)", [
            "- All-gap density-1 regular exclusion.",
            "- Gap-3 re-formalization (crediting Kazuya",
            "  H PR #203); Gap-4 unique m=66; Gap-5.",
            "- Fermat-prime & prime-pair SRG parameter",
            "  rigidity (4 known Fermat primes).",
            "- Odd Gap-6: h=3 excluded at N=41; N=49",
            "  h=3 forces 76<=D_R<=136, D_R=4 mod 6.",
            "- B(3,14) caps (open) + 13 C99 configs.",
            "- Credits Yong (Oct 20) & tre1d on B(4,9).",
        ], "#0d6e5b"),
        ("Part III: Copy-Lift Formalizations (12 Mod.)", [
            "- Formalizes Beisel 6-copy & jamesal1 lift.",
            "- Odd-s 5-copy & hitting-set deletion",
            "  (pentagon 6N-2|D|, anti-heptagon 5N-|H|).",
            "- 6 selected first-formal candidates (Dec 23):",
            "  R(3,3,14)>=277 (Beisel), R(7,17)>=736 (Jang),",
            "  R(5,14)>=277, R(5,15)>=313, R(5,23)>=661",
            "  (jamesal1 lift/Mitchell), R(5,19)>=469.",
            "- 0 new numerical records claimed; 47 total.",
            "- All 79 Lean files byte-identical to v1.0.0.",
        ], "#b85c38"),
    ]
    for idx, (hdr, lines, col) in enumerate(boxes):
        x0 = 42 + idx * 380
        ax.add_patch(mpatches.Rectangle((x0, 70), 358, 314, facecolor="#ffffff", edgecolor="#000000", linewidth=1.0))
        ax.add_patch(mpatches.Rectangle((x0, 377), 358, 7, facecolor=col, edgecolor="none"))
        ax.text(x0 + 14, 353, hdr, color="#102542", fontsize=11.0, fontweight="bold", va="center")
        step = 28.0
        for k, ln in enumerate(lines):
            ax.text(x0 + 14, 323 - k * step, ln, color="#000000", fontsize=8.4, va="center")

    ax.add_patch(mpatches.Rectangle((0, 0), 1200, 52, facecolor="#f0f4f8", edgecolor="none"))
    ax.text(42, 26, "Christopher Hamilton (ORCID: 0009-0007-5367-8615)  |  DOI: 10.5281/zenodo.25657401 (v1.2.0)  |  2026-12-26",
            color="#102542", fontsize=10.0, va="center")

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
    print("FIGURES_AND_CARD_V120_BUILT_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
