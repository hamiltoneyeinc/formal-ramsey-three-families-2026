# Formal Ramsey Theory Across Three Families: Quadrilateral-Book Exact Closures, Off-Diagonal Book Rigidity, and Copy-Lift Lower Bounds

**Author:** Christopher Hamilton (ORCID: `0009-0007-5367-8615`)  
**Zenodo Permanent Archive (v1.2.0):** [`10.5281/zenodo.25657401`](https://doi.org/10.5281/zenodo.25657401) (Concept DOI: [`10.5281/zenodo.25574629`](https://doi.org/10.5281/zenodo.25574629); supersedes `v1.1.0` `10.5281/zenodo.25579345` and `v1.0.0` `10.5281/zenodo.25574630`)  
**Date:** December 23, 2026 (**v1.2.0**, revised December 26, 2026)  
**License:** MIT (`LICENSE`)

## Summary

A three-part pure-mathematics preprint series (unified compendium plus standalone Parts I, II, and III), forty-five zero-sorry Lean 4.33.1 modules (seventy series source files plus nine shared upstream base files; `leanchecker` exit 0, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only), nine dual-verified `graph6` witnesses, two distinct CaDiCaL + `cake_lpr` LRAT refutation receipts with deterministic CNF generators reproducing all 37 DIMACS CNFs byte-for-byte, and standalone verification scripts.

- **Part I (17 modules — Reconciled Prior Art + Newly Published `C4OddBooks.lean` & `EvenT4` Records):**
  - **New infinite odd `sub1` family (`lean/C4OddBooks.lean`, `r_c4_book_sub1_le`):** Proves `R(C_4, B_{q^2-q-1}) <= q^2+q` for all integers `q >= 4`, new for all odd `q >= 9` (even `q` follows from Firke et al. 2013 + Boza Prop. 5.1). Paired with Zhang–Chen–Cheng `[ZhaCC3]` + Boza Prop. 3.4 lower bounds for odd prime powers `q >= 9`, specialization yields exact values including `R(C_4, B_71) = 90` (closing Boza's `[90, 91]`), `R(C_4, B_109) = 132`, and `R(C_4, B_155) = 182`.
  - **New odd `sub0` closures in the uncovered Füredi gap `9 <= q <= 189` (`lean/C4OddBooks.lean`, `r_c4_book_sub0_le` & `r_c4_book_all_prime_powers_sub0_exact`):** Proves `R(C_4, B_{q^2-q}) <= q^2+q+1` for all integers `q >= 4` and exact equality for all prime powers, closing the odd gap `9 <= q <= 189` left open by Füredi's unpublished July 1988 manuscript (`q > 190`) + Boza Prop. 5.1, with named exact theorems `r_c4_b72_eq_91` (`R(C_4, B_72) = 91`), `r_c4_b110_eq_133` (`R(C_4, B_110) = 133`), and `r_c4_b156_eq_183` (`R(C_4, B_156) = 183`), all 41 non-Mersenne odd prime powers `17 <= q <= 181`, and (via `lean/C4MersenneAndExact41.lean`) the four odd Mersenne cases `q in {15, 31, 63, 127}` including composite `R(C_4, B_210) = 241` (`r_c4_b210_eq_241`) and `R(C_4, B_3906) = 4033` (`r_c4_b3906_eq_4033`) (crediting `[ZhaCC2]` + Boza Prop. 3.4 for Mersenne lower bounds; `q = 255` `B_64770 = 65281` follows from Füredi 1988 + Boza; Chen and Zhong's Dec 23 unrefereed repository gives independent arguments for `sub0`, `sub1`, and Mersenne).
  - **New infinite uncovered `EvenT4` complement (`lean/C4BookOffset2And4Infinite.lean`, `r_c4_book_even_t4_band_le`):** Proves `R(C_4, B_{q^2-q+4}) <= q^2+q+6` on `EvenT4.indices`; remains new on the infinite relative-density-zero complement not covered by Alcantara Thm. 2 + Boza Cor. 3.2.
  - **Direct Lean formalizations & confirmations (reconciled against Luis Boza `10.5281/zenodo.22086492` and surveyed sources):** Direct Lean proofs for FRS 1978 Problem 1 (`R(C_4, B_{q^2-q+1}) <= q^2+q+3` for prime powers `q != 11`, density 1; previously implied via Boza Cor. 3.2 by Tse, Boza, Waddle, Yi Yu, and Kawane, and later superseded numerically by Chen and Zhong's unrefereed `<= q^2+q+2`), the `q = 11` `Lift45` reduction (later addressed in our Dec 25 hybrid addendum `10.5281/zenodo.25642178` for `<= 135`, weaker than Chen and Zhong's earlier unrefereed `134`), an unconditional Lean confirmation of Boza's stated `R(C_4, B_41) = 56`, an independent Lean-plus-two-encoding `cake_lpr` confirmation of Boza's `R(C_4, B_21) = 32` (37 deterministically regenerated CNFs), and six verified lower-bound witnesses (4 matching Boza Table 2 at `B_37, B_44, B_45, B_46` with Notario `B_44 <= 60`, and 2 weaker at `B_35, B_36`).
- **Part II (16 modules):** Proves all-gap density-1 regular-coloring exclusions, re-formalizes Kazuya H's gap-3 theorem (`leaps-in-bounds` PR #203), proves unique gap-4 regularity (`m = 66`), gap-5 regular exclusions and square loss windows, Fermat-prime and prime-pair SRG parameter rigidity, degree bounds for `B(3, 14)` (open here) and `B(2, n)`, odd gap-6 spectral exclusions at `N = 41` and `N = 49` (open), and an archived C99 enumerator ruling out 13 symmetry configurations across 6 open book targets (crediting J. Yong `10.5281/zenodo.23510386`, Oct 20 unrefereed, and `tre1d`, Dec 3 Lean, for `R(B_4, B_9) = 27`).
- **Part III (12 modules, 37 source files):** Formalizes Beisel's six-copy multicolor lift and `jamesal1`'s ordered six-label lift, proves odd-`s` 5-copy and ordered-pentagon / anti-heptagon deletion theorems, and reconciles all 47 formalized lower-bound conjuncts (33 unconditional, 14 conditional; **zero new numerical world records claimed**; 6 selected first-formal candidates in pure-kernel Lean 4 as of Dec 23, 2026).

## Revision Notes (v1.2.0, December 26, 2026)

1. **Luis Boza (`10.5281/zenodo.22086492`, Aug 24, 2026) & comprehensive prior-art reconciliation:** Reclassified FRS `<= q^2+q+3`, `AllT2`, even `t=3`, `B_21 = 32`, `B_41 = 56`, and all six finite lower-bound witnesses (`B_35..37`, `B_44..46`), fixed the erroneous `[LiLP]` attribution for `R(C_4, B_{q^2-q}) = q^2+q+1`, credited Füredi (1988 ms.), Firke et al., Waddle, Yi Yu, Kawane, Jain, Alcantara, Notario, and Chen–Zhong in Part I, and credited J. Yong (`23510386`) ahead of `tre1d` for `R(B_4, B_9) = 27` in Part II.
2. **Explicit publication of pre-existing `C4OddBooks.lean` & `EvenT4` records:** Explicitly printed the new `sub0` (`B_72=91, B_110=133, B_156=183`, 41 non-Mersenne odd prime powers `17..181`, Mersenne `q in {15,31,63,127}`), infinite odd `sub1` (`B_71=90, B_109=132, B_155=182`), and uncovered `EvenT4` results already proved in `lean/` since `v1.0.0`.
3. **Frozen proof integrity:** All 79 Lean source files, 9 `graph6` witnesses, `scripts/verify_all.py`, `scripts/c4_b21_cnf_generators.py`, `scripts/exact_2block_enum.c`, and all legacy receipts under `receipts/` remain byte-identical to `v1.1.0` (with all 79 Lean files byte-identical to `v1.0.0`). See `receipts/attribution_update_v120.json` (which supersedes historical version/page metadata in frozen `receipts/verification_receipt.json`). This version supersedes earlier versions and mirrors.

## Repository Layout

- `paper/main.pdf` & `paper/main.tex` — Unified three-part series compendium (`v1.2.0`)
- `paper/part1_c4_book/paper1.pdf` — Part I: Quadrilateral-Book Ramsey Numbers (`v1.2.0`)
- `paper/part2_book_srg/paper2.pdf` — Part II: Off-Diagonal Book Ramsey Theory & SRG Parameter Rigidity (`v1.2.0`)
- `paper/part3_classical_copy/paper3.pdf` — Part III: Formal Ramsey Copy Constructions & Hitting-Set Deletion Theorems (`v1.2.0`)
- `lean/` — All 79 Lean 4.33.1 source files (45 series modules / 70 files + 9 shared upstream base files; byte-identical to `v1.0.0`). *Note:* Three Part III files retain their `v1.0.0` filenames solely for byte-identity; zero new numerical world records are claimed in Part III.
- `witnesses/` — 9 dual-verified `graph6` witnesses for Part I
- `receipts/` — Frozen legacy `verification_receipt.json`, `witness_manifest.json`, two-encoding `cake_lpr` receipts for `R(C_4, B_21) = 32`, `exact_2block_nonexistence_receipt.json`, and `attribution_update_v120.json`
- `scripts/verify_all.py`, `scripts/c4_b21_cnf_generators.py`, `scripts/exact_2block_enum.c`, `scripts/build_figures.py`

## Clean-Room Verification

Because `scripts/verify_all.py` checks an exact file bijection against `SHA256SUMS`, run it on a clean release export (such as the Zenodo tarball or a `git archive` export without `.git/`):

```bash
sha256sum --strict -c SHA256SUMS
mkdir -p ../verify_clean && git archive HEAD | tar -x -C ../verify_clean
(cd ../verify_clean && env -i PATH=/usr/bin:/bin python3 -B -OO scripts/verify_all.py)
```
