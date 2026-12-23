import C4MersenneAndExact41
import C4OddFRS7Infinite
import C4EvenT2DensityOne
import C4BookLiLPAndWitnesses
import C4BookOffset2And4Infinite
import C4FRS7CompleteResolution
import C4RegularNearMooreComplete
import C4BookOffset3Infinite
import C4Q11StructuralObstruction
import C4FRS7LowerWindowStructure
import C4BookUniversalReimanBounds
import C4B21ExactCaseTree
import C4OffsetLowerWindowAllT
import C4OddPolarityDeletionsAndExact
import C4AllPrimePowerExactFamily

/-!
# Four-cycles versus books

The two reductions for twenty-one pages differ only at one leaf.
The first three thresholds follow from small colorings and degree bounds.
-/

/-- Excluding all eight signed intersections excludes the original predicate. -/
theorem cube_split_3_unsat {α : Type*} (P p₁ p₂ p₃ : α → Prop)
    (h111 : ¬ ∃ x, P x ∧ p₁ x ∧ p₂ x ∧ p₃ x)
    (h110 : ¬ ∃ x, P x ∧ p₁ x ∧ p₂ x ∧ ¬p₃ x)
    (h101 : ¬ ∃ x, P x ∧ p₁ x ∧ ¬p₂ x ∧ p₃ x)
    (h100 : ¬ ∃ x, P x ∧ p₁ x ∧ ¬p₂ x ∧ ¬p₃ x)
    (h011 : ¬ ∃ x, P x ∧ ¬p₁ x ∧ p₂ x ∧ p₃ x)
    (h010 : ¬ ∃ x, P x ∧ ¬p₁ x ∧ p₂ x ∧ ¬p₃ x)
    (h001 : ¬ ∃ x, P x ∧ ¬p₁ x ∧ ¬p₂ x ∧ p₃ x)
    (h000 : ¬ ∃ x, P x ∧ ¬p₁ x ∧ ¬p₂ x ∧ ¬p₃ x) :
    ∀ x, ¬ P x := by
  intro x hx
  by_cases a : p₁ x <;> by_cases b : p₂ x <;> by_cases c : p₃ x
  · exact h111 ⟨x, hx, a, b, c⟩
  · exact h110 ⟨x, hx, a, b, c⟩
  · exact h101 ⟨x, hx, a, b, c⟩
  · exact h100 ⟨x, hx, a, b, c⟩
  · exact h011 ⟨x, hx, a, b, c⟩
  · exact h010 ⟨x, hx, a, b, c⟩
  · exact h001 ⟨x, hx, a, b, c⟩
  · exact h000 ⟨x, hx, a, b, c⟩

namespace B21

/-- The four, three and two exclusions in phases one, two and four,
together with the five unchanged exclusions in phase three. -/
def FourteenLeaves : Prop :=
  Phase1 ∧ Phase2 ∧ Phase4 ∧ Excluded Satisfies_P3_K2_iso_m2_L2 ∧
  Excluded Satisfies_P3_K2_iso_m2_L6 ∧ Excluded Satisfies_P3_K2_e12_m1_L2 ∧
  Excluded Satisfies_P3_K2_e12_m1_L4 ∧ Excluded Satisfies_P3_K2_e12_m1_L6

/-- A positive sign denotes a red edge to vertex 26. -/
def L4Cube (a b c : Bool) (G : Graph) : Prop :=
  Satisfies_P3_K2_iso_m2_L4 G ∧
    (if a then G.adj 10 26 else ¬G.adj 10 26) ∧
    (if b then G.adj 14 26 else ¬G.adj 14 26) ∧
    (if c then G.adj 18 26 else ¬G.adj 18 26)

end B21

open B21

/-- Splitting the isolated L4 case preserves the exact reduction. -/
theorem r_c4_b21_eq_32_of_14_leaves_and_8_l4_cubes (leaves : FourteenLeaves)
    (cubes : ∀ a b c, Excluded (L4Cube a b c)) : IsExactC4Book 21 32 := by
  obtain ⟨p1, p2, p4, l2, rest⟩ := leaves
  have split := cube_split_3_unsat Satisfies_P3_K2_iso_m2_L4
    (fun G => G.adj 10 26) (fun G => G.adj 14 26) (fun G => G.adj 18 26)
    (cubes true true true) (cubes true true false) (cubes true false true) (cubes true false false)
    (cubes false true true) (cubes false true false) (cubes false false true) (cubes false false false)
  exact r_c4_b21_eq_32_of_15_cases p1 p2 ⟨l2, not_exists.mpr split, rest⟩ p4

open Finset
open private BookMasks.realize blueNeighborhood denseStar from C4BookLiLPAndWitnesses

/-- Two disjoint red triangles suffice on six vertices. On seven vertices
a blue neighborhood of size four already forces a two-page book. -/
theorem r_c4_b2_eq_7 : IsExactC4Book 2 7 := by
  obtain ⟨G⟩ := r_c4_b1_eq_7.1
  refine ⟨⟨G.mono (by decide)⟩, fun H =>
    r_c4_star_parsons_ub 4 (by decide) (N := 7) (by decide +kernel)
      ⟨H.red, H.loopless, H.symm, H.c4, ?_⟩⟩
  exact blueNeighborhood H (fun h => denseStar h (by omega))

/-- The lower coloring has a triangle on each of {0,1,2} and {3,6,7},
joined by the paths 0–3, 1–4–6 and 2–5–7. At order nine a vertex of
red degree four leaves four blue neighbors of internal red degree at least two. -/
theorem r_c4_b3_eq_9 : IsExactC4Book 3 9 := by
  refine ⟨BookMasks.realize (rows := [14, 21, 35, 193, 66, 132, 152, 104])
    (by decide +kernel), fun G => ?_⟩
  have lower (x) : 3 ≤ (G.red x).card := by
    have := blueNeighborhood G (r_c4_star_parsons_ub 3 (by decide)) x
    rw [show c4StarBound 3 = 6 by decide +kernel] at this
    omega
  -- The sum of nine degrees cannot be 27.
  have high : ∃ x, 4 ≤ (G.red x).card := by
    by_contra! h
    obtain ⟨k, hk⟩ := G.even_sum univ
    have d (x) : (G.red x).card = 3 := by have := lower x; have := h x; omega
    simp only [inter_univ, d, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hk
    omega
  obtain ⟨x, hx⟩ := high
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have sum := sum_le_sum (s := G.red x) fun y _ => lower y
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at sum
  let S := univ \ insert x (G.red x)
  have size : S.card = 4 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem (G.loopless x),
      card_univ, Fintype.card_fin]
    omega
  have inside (y) (hy : y ∈ S) : 2 ≤ (G.red y ∩ S).card := by
    obtain ⟨ne, blue⟩ := not_or.mp (mt mem_insert.mpr (mem_sdiff.mp hy).2)
    unfold S
    rw [← inter_sdiff_assoc, inter_univ, sdiff_insert_of_notMem (mt G.symm.mp blue)]
    have := G.c4 ne
    have := card_sdiff_add_card_inter (G.red y) (G.red x)
    have := lower y
    omega
  -- Two nonadjacent vertices would share the other two as red neighbors.
  have edge {y z} (hy : y ∈ S) (hz : z ∈ S) (ne : y ≠ z) : z ∈ G.red y := by
    by_contra h
    have sub : insert y (insert z ((G.red y ∩ S) ∪ (G.red z ∩ S))) ⊆ S :=
      insert_subset hy (insert_subset hz (union_subset inter_subset_right inter_subset_right))
    have cap := card_le_card sub
    rw [card_insert_of_notMem (by simp [ne, G.loopless, mt G.symm.mp h]),
      card_insert_of_notMem (by simp [G.loopless, h])] at cap
    have := (card_le_card (inter_subset_inter (inter_subset_left (s₂ := S))
      (inter_subset_left (s₂ := S)))).trans (G.c4 ne)
    have := card_union_add_card_inter (G.red y ∩ S) (G.red z ∩ S)
    have := inside y hy
    have := inside z hz
    omega
  obtain ⟨a, ha, b, hb, c, hc, d, hd, ab, ac, ad, bc, bd, cd⟩ :=
    three_lt_card.mp (show 3 < S.card by omega)
  exact cd (card_le_one.mp (G.c4 ab) c (mem_inter.mpr ⟨edge ha hc ac, edge hb hc bc⟩)
    d (mem_inter.mpr ⟨edge ha hd ad, edge hb hd bd⟩))

open Filter Topology Q11

/-- Exact thresholds, bounds and structural restrictions for four-cycles
versus books. The last two implications give alternative sufficient
conditions for the twenty-one-page threshold. -/
theorem paper1_c4_book_master_summary :
    -- The first offset and its density among all parameters.
    (∀ q : ℕ, 4 ≤ q → IsPrimePow q → q ≠ 11 →
      Nonempty (C4BookGraph (q^2 + q + 1) (q^2 - q + 1)) ∧
      (C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False)) ∧
    (∀ p a : ℕ, p.Prime → 1 ≤ a → 3 ≤ p^a →
      Nonempty (C4BookGraph ((p^a)^2 + p^a + 1) ((p^a)^2 - p^a + 1))) ∧
    (∀ n, ∀ q ∈ FRS7Complete.indices n, q < n ∧ 4 ≤ q ∧
      (C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False)) ∧
    Tendsto (fun n => ((FRS7Complete.indices n).card : ℝ) / n) atTop (𝓝 1) ∧
    -- Defect cycles at the exceptional parameter.
    (∀ G : C4BookGraph 135 111,
      (∀ i j, SameCycle G i j → j ∉ G.red i) ∧
      ((frame G).core = ∅ ∧ ∀ i j, j ∈ G.red i → (G.red i ∩ G.red j).card = 1) ∧
      ((∀ i, ((triangles G).filter (i ∈ ·)).card = 6) ∧ (triangles G).card = 270) ∧
      (Q11.multiplicity G (-3) = Q11.multiplicity G 3 + 4 ∧
        (cycles G).card = 5 + 2 * Q11.multiplicity G 3) ∧
      (Odd (cycles G).card ∧ 5 ≤ (cycles G).card) ∧
      (∀ r ∈ cycles G, Q11.M G r r = 0 ∧ (∑ s ∈ cycles G, Q11.M G r s) = 12 ∧
        ∀ s ∈ cycles G, (∀ i ∈ r, (G.red i ∩ s).card = Q11.M G r s) ∧
          r.card * Q11.M G r s = s.card * Q11.M G s r ∧
          ∑ k ∈ cycles G, Q11.M G r k * Q11.M G k s =
            9 * (if r = s then 1 else 0) + s.card) ∧
      ((∑ r ∈ cycles G, r.card) = 135 ∧ ∀ r ∈ cycles G, 3 ≤ r.card ∧ r.card ≤ 27 ∧
        (r.card = 27 → ∀ s ∈ cycles G, s ≠ r → Q11.M G s r = 3)) ∧
      ((cycles G).card = 5 → ∀ r ∈ cycles G, r.card = 27 ∧
        ∀ s ∈ cycles G, r ≠ s → Q11.M G r s = 3)) ∧
    (∀ q : ℕ, 2 ≤ q →
      (C4RegularGraph (q^2 + q + 1) (q + 1) → False) ∧
      (C4RegularGraph (q^2 + q + 2) (q + 1) → False) ∧
      (4 ≤ q → q ≠ 11 → ¬ (Odd q ∧ IsSquare (q + 1)) →
        C4RegularGraph (q^2 + q + 3) (q + 1) → False)) ∧
    -- The second and third densities count q. The fourth counts k with q = 2k.
    (C4BookGraph 76 58 → False) ∧
    (∀ n, ∀ q ∈ AllT2.indices n, q < n ∧ 4 ≤ q ∧
      (C4BookGraph (q^2 + q + 4) (q^2 - q + 2) → False)) ∧
    Tendsto (fun n => ((AllT2.indices n).card : ℝ) / n) atTop (𝓝 (3/4)) ∧
    (∀ q : ℕ, Even q → 6 ≤ q → C4BookGraph (q^2 + q + 5) (q^2 - q + 3) → False) ∧
    (∀ n, ∀ q ∈ AllT3.indices n, q < n ∧ Even q ∧
      (C4BookGraph (q^2 + q + 5) (q^2 - q + 3) → False)) ∧
    Tendsto (fun n => ((AllT3.indices n).card : ℝ) / n) atTop (𝓝 (1/4)) ∧
    (∀ n, ∀ k ∈ EvenT4.indices n,
      C4BookGraph ((2*k)^2 + 2*k + 6) ((2*k)^2 - 2*k + 4) → False) ∧
    Tendsto (fun n => ((EvenT4.indices n).card : ℝ) / n) atTop (𝓝 (1/2)) ∧
    -- The quadratic obstruction and the two-vertex error in the square-root bound.
    (∀ n N : ℕ, 7 ≤ N → 4*N - 3 < (N - 1 - n)^2 → C4BookGraph N n → False) ∧
    (∀ n : ℕ, 1 ≤ n → C4BookGraph (n + 4 + Nat.sqrt (4*n + 5)) n → False) ∧
    (∀ p a : ℕ, p.Prime → 1 ≤ a → 4 ≤ p^a →
      let q := p^a
      let n := q^2 - q
      let r := n + 2*q + 1
      IsExactC4Book n r ∧ n + 4 + Nat.sqrt (4*n + 5) = r + 2 ∧
        (r : ℝ) - (n + 2 * Real.sqrt n) ∈ Set.Ioo 2 3) ∧
    Set.Infinite {n : ℕ | ∃ a : ℕ, 3 ≤ a ∧
      let q := 2^a - 1
      let r := n + 2*q + 1
      4 ≤ q ∧ ¬ q.Prime ∧ n = q^2 - q ∧ IsExactC4Book n r ∧
        n + 4 + Nat.sqrt (4*n + 5) = r + 2 ∧
        (r : ℝ) - (n + 2 * Real.sqrt n) ∈ Set.Ioo 2 3} ∧
    -- Low vertices one order below the upper bound.
    (∀ q t : ℕ, ∀ G : C4BookGraph (q^2 + q + 1 + t) (q^2 - q + t), G.LowStructure q) ∧
    (∀ q t : ℕ, 1 ≤ t → t + 3 ≤ q → ∀ G : C4BookGraph (q^2 + q + 1 + t) (q^2 - q + t),
      (∀ v, G.deg v = q ∨ G.deg v = q + 1) ∧
      (Even (G.low q).card ↔ Odd q ∨ Odd t) ∧
      (Odd q → (G.low q).card ≤ q + 1) ∧
      ((G.low q).card ≤ q + 2 ∨
        ((G.low q).card = q + 3 ∧ Even q ∧ Even t ∧ q = t + 4 ∧ 3 ∣ q)) ∧
      ((G.low q).card = q + 3 →
        (∀ a ∈ G.low q, (G.red a ∩ G.low q).card = 2) ∧
        (∀ x ∉ G.low q, (G.red x ∩ G.low q).card = 1))) ∧
    (∀ q : ℕ, 4 ≤ q → ∀ G : C4BookGraph (q^2 + q + 2) (q^2 - q + 1),
      (∀ v, G.deg v = q ∨ G.deg v = q + 1) ∧
      ((G.low q).Nonempty ∧ Even (G.low q).card ∧ 2 ≤ (G.low q).card) ∧
      (G.low q).card ≤ q + 2 ∧ (Odd q → (G.low q).card ≤ q + 1) ∧ G.LowStructure q) ∧
    -- Mersenne parameters and polarity deletions.
    (∀ a : ℕ, 3 ≤ a →
      let q := 2^a - 1
      IsExactC4Book (q^2 - q) (q^2 + q + 1)) ∧
    IsExactC4Book 210 241 ∧ IsExactC4Book 3906 4033 ∧ IsExactC4Book 64770 65281 ∧
    IsExactC4Book 41 56 ∧
    (∀ q r : ℕ, IsPrimePow q → 4 ≤ q → 1 ≤ r → r ≤ (q+3)/4 →
      IsExactC4Book (q^2 - q - 2*r) (q^2 + q + 1 - 2*r) ∧
      Nonempty (C4BookGraph (q^2 + q - 2*r) (q^2 - q - 2*r + 1)) ∧
      (C4BookGraph (q^2 + q + 2 - 2*r) (q^2 - q - 2*r + 1) → False)) ∧
    (∀ q k : ℕ, IsPrimePow q → Even q → 4 ≤ q → k ≤ q - 1 →
      IsExactC4Book (q^2 - q - k) (q^2 + q + 1 - k)) ∧
    IsExactC4Book 66 85 ∧ IsExactC4Book 68 87 ∧
    IsExactC4Book 104 127 ∧ IsExactC4Book 106 129 ∧
    IsExactC4Book 148 175 ∧ IsExactC4Book 150 177 ∧ IsExactC4Book 152 179 ∧
    (Nonempty (C4BookGraph 174 149) ∧ (C4BookGraph 176 149 → False)) ∧
    (Nonempty (C4BookGraph 176 151) ∧ (C4BookGraph 178 151 → False)) ∧
    -- Small thresholds, finite lower bounds and the two case reductions.
    Nonempty (C4BookGraph (c4StarBound (c4StarBound 1)) 1) ∧
    (∀ n : ℕ, 2 ≤ n → C4BookGraph (c4StarBound (c4StarBound n)) n → False) ∧
    IsExactC4Book 1 7 ∧ IsExactC4Book 2 7 ∧ IsExactC4Book 3 9 ∧
    Nonempty (C4BookGraph 47 35) ∧ Nonempty (C4BookGraph 48 36) ∧
    Nonempty (C4BookGraph 50 37) ∧ Nonempty (C4BookGraph 58 44) ∧
    Nonempty (C4BookGraph 59 45) ∧ Nonempty (C4BookGraph 60 46) ∧
    (Phase1 → Phase2 → Phase3 → Phase4 → IsExactC4Book 21 32) ∧
    (FourteenLeaves → (∀ a b c, Excluded (L4Cube a b c)) → IsExactC4Book 21 32) := by
  refine ⟨r_c4_book_frs7_all_prime_powers_window, r_c4_book_prime_power_frs7_ge,
    fun _ _ => FRS7Complete.mem_indices, r_c4_book_frs7_density_one, ?_,
    c4_regular_three_layer_classification, r_c4_b58_le_76, fun _ _ => AllT2.bound_of_mem_indices,
    r_c4_book_all_t2_density, r_c4_book_even_t3_le, fun _ _ => AllT3.bound_of_mem_indices,
    r_c4_book_all_t3_density, fun _ _ => EvenT4.bound_of_mem_indices, r_c4_book_even_t4_density,
    r_c4_book_universal_quadratic_le, r_c4_book_universal_sqrt_le,
    r_c4_book_prime_power_asymptotic_sharp, r_c4_book_mersenne_asymptotic_sharp,
    c4_offset_lower_structure, ?_, ?_, r_c4_book_mersenne_sub0_exact,
    r_c4_b210_eq_241, r_c4_b3906_eq_4033, r_c4_b64770_eq_65281, r_c4_b41_eq_56,
    ?_, r_c4_book_even_prime_power_all_offsets_exact, r_c4_b66_eq_85, r_c4_b68_eq_87,
    r_c4_b104_eq_127, r_c4_b106_eq_129, r_c4_b148_eq_175, r_c4_b150_eq_177, r_c4_b152_eq_179,
    r_c4_book_all_prime_power_odd_offset_width1 13 4 (by decide +kernel) (by decide)
      (by decide) (by decide),
    r_c4_book_all_prime_power_odd_offset_width1 13 3 (by decide +kernel) (by decide)
      (by decide) (by decide),
    r_c4_b1_frs_counterexample, r_c4_book_frs_gg_ub, r_c4_b1_eq_7, r_c4_b2_eq_7, r_c4_b3_eq_9,
    r_c4_b35_ge_48, r_c4_b36_ge_49, r_c4_b37_ge_51, r_c4_b44_ge_59, r_c4_b45_ge_60, r_c4_b46_ge_61,
    r_c4_b21_eq_32_of_15_cases, r_c4_b21_eq_32_of_14_leaves_and_8_l4_cubes⟩
  · intro G
    exact ⟨fun _ _ => q11_defect_cycles_independent G, q11_every_red_edge_unique_triangle G,
      q11_triangle_counts G, q11_spectral_multiplicities G, q11_defect_cycle_count_odd_ge_five G,
      q11_defect_cycle_equitable_quotient G, q11_defect_cycle_lengths G,
      q11_five_cycle_unique_parameters G⟩
  · intro q t ht hq G
    exact ⟨c4_offset_lower_deg_mem q t ht hq G, c4_offset_lower_parity q t ht hq G,
      c4_offset_lower_card_le_of_odd q t ht hq G, c4_offset_lower_card_cases q t ht hq G,
      c4_offset_lower_card_eq q t ht hq G⟩
  · intro q hq G
    exact ⟨c4_frs7_n2_deg_mem q hq G, c4_frs7_n2_low_nonempty_and_even q hq G,
      c4_frs7_n2_low_card_le q hq G, c4_frs7_n2_low_card_le_of_odd q hq G,
      c4_frs7_n2_low_no_dist2 q hq G, c4_frs7_n2_low_neighbors q hq G,
      c4_frs7_n2_low_components_clique_le_3 q hq G⟩
  · intro q r pp hq lo hi
    exact ⟨r_c4_book_all_prime_power_even_offset_exact q r pp hq lo hi,
      r_c4_book_all_prime_power_odd_offset_width1 q r pp hq lo hi⟩
