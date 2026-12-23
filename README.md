# Formal Ramsey Theory Across Three Families: Quadrilateral-Book Exact Closures, Off-Diagonal Book Rigidity, and Copy-Lift Lower Bounds

**Author:** Christopher Hamilton (ORCID: 0009-0007-5367-8615)  
**Date:** December 23, 2026  
**License:** MIT (`LICENSE`)

## Summary

A three-part pure-mathematics preprint series (unified 8-page compendium plus standalone Parts I, II, and III of 3, 3, and 3 pages), forty-five zero-sorry Lean 4.33.1 modules (seventy series source files plus nine shared upstream base files; leanchecker exit 0, standard axioms propext, Classical.choice, and Quot.sound only), nine dual-verified graph6 witnesses, two independent cake_lpr-verified LRAT refutation receipts, and standalone verification scripts. Part I (17 modules) resolves Problem 1 of Faudree, Rousseau, and Sheehan (1978) in the negative for every remaining open prime power q >= 7 with q != 11 (R(C_4, B_{q^2-q+1}) <= q^2+q+3; q = 4 was settled by Tse and q = 5 first established in our companion preprint DOI 10.5281/zenodo.25536723) and proves natural density 1 across all integers q; reduces the sole prime-power exception q = 11 (R(C_4, B_111) <= 135, open) to an exact equivalence with a 45-triple lift excluding 5- and 7-cycle defect quotients; formalizes in pure-kernel Lean 4 the prime-power polarity-deletion family of Li, Lin, and Peng (2023) (Theorems 2-3, parameterized via t = q+1-2r) and extends it to the even-prime-power k=1 boundary (R(C_4, B_{q^2-q-1})=q^2+q), the new composite Mersenne exact family q = 2^a - 1 (B_210=241, B_3906=4033, B_64770=65281), the new exact value R(C_4, B_41) = 56, and six new lower bounds (B_35 >= 48 through B_46 >= 61, crediting Tse, Boza, Radziszowski, zach7036, and prior Zenodo records 10.5281/zenodo.25504249 and 10.5281/zenodo.25536723); and establishes R(C_4, B_21) = 32 via a pure-kernel Lean case tree paired with dual-encoding CaDiCaL + cake_lpr UNSAT proofs. Part II (16 modules) establishes all-gap density-1 regular-coloring exclusions, unconditional gap-3 bounds for non-square m+2, unique gap-4 regularity (m = 66), complete gap-5 mod-4 exclusions and square degree-loss windows (m in {20, 31, 44}), Fermat-prime and prime-pair SRG global uniqueness, degree bounds for B(3, 14) (R(B_3, B_14) <= 32 remains open) and degree bounds for B(2, n) (sharp for odd n >= 3), odd gap-6 spectral exclusions eliminating h = 3 at N = 41 (B(7, 13)) and forcing directed red deficit 76 <= D_R <= 136, D_R = 4 mod 6 at N = 49, h = 3 (B(9, 15); both full upper bounds remain open), and an archived C99 exact 2-block enumerator ruling out 13 symmetry classes across 6 open book targets (crediting Rousseau-Sheehan, Nikiforov-Rousseau, Lidicky et al., Wesley, laserbear, Royle and Holt, iFrav, himin397, akfldk1028, and tre1d for R(B_4, B_9) = 27 which is excluded from novelty claims). Part III (12 modules, 37 source files) formalizes zero-deletion odd-s 5-copy lifts (t >= 1), 6-copy multicolor lifts, and ordered-pentagon (k >= 4) / anti-heptagon deletion surgery, lifting Ramsey witness graphs credited to G. Exoo (2013), A. Nagda, P. Raghavan, and A. Thakurta, M. Kolodyazhny, S. Coniglio et al., Charlie (Hok Pun) Yu, jamesal1, and ste-al, establishing eleven unconditional pure-kernel lower-bound improvements over live December 23, 2026 ramseygraphs.org tables and /new submissions (R(5,14)>=277, R(3,3,14)>=277, R(5,15)>=313 [+12 vs W. Mitchell 5-15-300-1 = 301; +21 vs table 292], R(5,16)>=355, R(5,18)>=427, R(5,19)>=469, R(5,22)>=625, R(5,23)>=661, R(7,17)>=736 [first pure-kernel Lean proof matching pending unchecked 7-17-735-1 by Byungkun Jang], R(7,22)>=1261 [+35 vs step-rule 1226], and R(7,23)>=1256 [>=1261 by monotonicity]), ten unconditional multicolor bounds beyond the table up to 9,072 vertices, and three strictly separated explicit-hypothesis cited-base records (R(5,26)>=717 assuming alpha(G140)<23, R(7,23)>=1291 assuming alpha(G258)<20, R(7,24)>=1331 assuming alpha(G266)<21), crediting Kuznetsov, Beisel, jamesal1, ste-al, Byungkun Jang, W. Mitchell, Exoo, Nagda-Raghavan-Thakurta, Kolodyazhny, Coniglio et al., Charlie Yu, Su Wenlong, Luo Haipeng, Dauth, Angeltveit-McKay, and Radziszowski (DS1 Rev. 18) while explicitly disclosing all twenty tied or dominated synthesis corollaries.

## Repository Layout

- `paper/main.pdf` (`8` pages) & `paper/main.tex` — Unified three-part series compendium
- `paper/part1_c4_book/paper1.pdf` (`3` pages) — Part I: Quadrilateral-Book Ramsey Numbers
- `paper/part2_book_srg/paper2.pdf` (`3` pages) — Part II: Off-Diagonal Book Ramsey Theory & SRG Rigidity
- `paper/part3_classical_copy/paper3.pdf` (`3` pages) — Part III: Universal Copy-Lift Ramsey Lower Bounds
- `lean/` — All 79 Lean 4.33.1 source files (45 series modules / 70 files + 9 shared upstream base files; zero `sorry`, zero `native_decide`, standard axioms only)
- `witnesses/` — 9 dual-verified `graph6` witnesses for Part I (matching Lean 4 lower-bound proofs, including exact bitmask parity on all 4 explicit Lean witness tables `B_35`, `B_36`, `B_37`, `B_41`)
- `receipts/` — `verification_receipt.json`, `witness_manifest.json`, sanitized dual-encoding `cake_lpr` receipts for `R(C_4, B_21) = 32` (with all 8 `L4Cube` assignments), and `exact_2block_nonexistence_receipt.json`
- `scripts/verify_all.py` — Zero-dependency clean-room verifier (verifies all `SHA256SUMS` and pinned receipts even under `-OO`)
- `scripts/exact_2block_enum.c` — Archived C99 exact 2-block/dihedral enumerator (reproduces 1 self-test HIT + 13 UNSAT configurations in under 0.5 s)
- `scripts/build_figures.py` — Reproducible vector figure generator

## Clean-Room Verification

```bash
sha256sum --strict -c SHA256SUMS
env -i PATH=/usr/bin:/bin python3 -B -OO scripts/verify_all.py
```
