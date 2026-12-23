import C4RegularNearMooreComplete

/-! Degrees and the induced subgraph on vertices of degree q at order q² + q + 2. -/

open Finset

namespace C4BookGraph

variable {N n : ℕ} (G : C4BookGraph N n)

abbrev deg (x : Fin N) := (G.red x).card
abbrev adj (x y : Fin N) := y ∈ G.red x

end C4BookGraph

section

variable (q : ℕ) (hq : 4 ≤ q) (G : C4BookGraph (q ^ 2 + q + 2) (q ^ 2 - q + 1))
include hq

private theorem lower_window_gap : q ^ 2 + q + 2 = q ^ 2 - q + 1 + 2 * q + 1 := by
  have : q ≤ q ^ 2 := by nlinarith
  omega

/-- In the blue neighborhood of x every induced red degree is at least 2q − d(x).
If d(x) < q, the two-step count forces d(x) = 0, making that bound 2q. -/
private theorem lower_window_min (x : Fin (q ^ 2 + q + 2)) : q ≤ (G.red x).card := by
  by_contra! h
  let S := univ \ insert x (G.red x)
  have hs : S.card + ((G.red x).card + 1) = q ^ 2 + q + 2 := by
    simpa only [S, card_insert_of_notMem (G.loopless x), card_univ, Fintype.card_fin] using
      card_sdiff_add_card_eq_card (subset_univ (insert x (G.red x)))
  have d (y) (hy : y ∈ S) : 2 * q ≤ (G.red y ∩ S).card + (G.red x).card := by
    obtain ⟨hne, hn⟩ := not_or.mp (mt mem_insert.mpr (mem_sdiff.mp hy).2)
    have hn' : x ∉ G.red y := mt G.symm.mp hn
    unfold S
    rw [← inter_sdiff_assoc, inter_univ, sdiff_insert_of_notMem hn']
    have := G.book hne hn'
    have := lower_window_gap q hq
    have := card_union_add_card_inter (G.red y) (G.red x)
    have := card_sdiff_add_card_inter (G.red y) (G.red x)
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hw := G.walks hy (inter_subset_left (s₁ := G.red y) (s₂ := S))
  have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => q + 1)
    (g := fun z => (G.red z ∩ S).card) fun z hz => by
      have := d z (mem_inter.mp hz).2
      omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have hm := d y hy
  have he : (G.red x).card = 0 := by
    nlinarith [Nat.mul_le_mul_right q (show q + 1 ≤ (G.red y ∩ S).card by omega)]
  nlinarith [Nat.mul_le_mul_right q (show 2 * q ≤ (G.red y ∩ S).card by omega)]

/-- At most two neighbors can contribute less than q + 1 to the degree sum. -/
theorem c4_frs7_n2_deg_mem (x : Fin (q ^ 2 + q + 2)) :
    G.deg x = q ∨ G.deg x = q + 1 := by
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have hl := sum_le_sum (s := G.red x) (f := fun _ => q + 1)
    (g := fun y => (G.red y).card + if y ∈ G.low q then 1 else 0) fun y _ => by
      have := lower_window_min q hq G y
      split <;> rename_i hy <;> rw [G.mem_low] at hy <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter, Nat.cast_id] at hl
  have ha := G.at_most_two (lower_window_gap q hq) x
  unfold C4BookGraph.lowDegree at ha
  have hm := lower_window_min q hq G x
  unfold C4BookGraph.deg
  by_contra! h
  nlinarith [Nat.mul_le_mul_right q (show q + 2 ≤ (G.red x).card by omega)]

/-- The regular case is impossible. Each low vertex accounts for one unit
of the difference between the regular degree sum and the actual degree sum. -/
theorem c4_frs7_n2_low_nonempty_and_even :
    (G.low q).Nonempty ∧ Even (G.low q).card ∧ 2 ≤ (G.low q).card := by
  have high (x) (hx : x ∉ G.low q) : (G.red x).card = q + 1 :=
    (c4_frs7_n2_deg_mem q hq G x).resolve_left (mt G.mem_low.mpr hx)
  have hne : (G.low q).Nonempty := by
    by_contra h
    exact c4_regular_q2_q_2_impossible q (by omega) {
      red := G.red
      loopless := G.loopless
      symm := G.symm
      c4 := G.c4
      degree := fun x => high x (fun hx => h ⟨x, hx⟩) }
  have he : Even (G.low q).card := by
    have hs : ∑ x, ((G.red x).card + if x ∈ G.low q then 1 else 0) =
        (univ : Finset (Fin (q ^ 2 + q + 2))).card * (q + 1) := by
      apply sum_const_nat
      intro x _
      split <;> rename_i hx
      · rw [G.mem_low.mp hx]
      · rw [high x hx, add_zero]
    rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id,
      card_univ, Fintype.card_fin] at hs
    have hn : Even (q ^ 2 + q + 2) := by
      rw [sq, ← Nat.mul_succ]
      exact (Nat.even_mul_succ_self q).add even_two
    have ht := hn.mul_right (q + 1)
    rw [← hs, Nat.even_add] at ht
    exact ht.mp (by simpa only [Even, inter_univ] using G.even_sum univ)
  refine ⟨hne, he, ?_⟩
  have := card_pos.mpr hne
  have := Nat.even_iff.mp he
  omega

theorem c4_frs7_n2_low_no_dist2 (u) (hu : u ∈ G.low q) (v) (hv : v ∈ G.low q)
    (hne : u ≠ v) (hn : ¬G.adj u v) : (G.red u ∩ G.red v).card = 0 := by
  by_contra! h
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact hn (G.low_adjacent (lower_window_gap q hq) hu hv hne
    (mem_inter.mp hw).1 (mem_inter.mp hw).2)

/-- The center of a pair of low neighbors may itself have either degree. -/
theorem c4_frs7_n2_low_neighbors (w : Fin (q ^ 2 + q + 2)) :
    (G.red w ∩ G.low q).card ≤ 2 ∧
      (↑(G.red w ∩ G.low q) : Set _).Pairwise G.adj := by
  refine ⟨G.at_most_two (lower_window_gap q hq) w, ?_⟩
  intro u hu v hv hne
  obtain ⟨hwu, lu⟩ := mem_inter.mp hu
  obtain ⟨hwv, lv⟩ := mem_inter.mp hv
  exact G.low_adjacent (lower_window_gap q hq) lu lv hne (G.symm.mp hwu) (G.symm.mp hwv)

/-- The component of u in the low subgraph equals its closed low neighborhood.
It is a singleton, an edge or a triangle. -/
theorem c4_frs7_n2_low_components_clique_le_3 (u) (hu : u ∈ G.low q) :
    let C := insert u (G.red u ∩ G.low q)
    C.card ≤ 3 ∧ (↑C : Set _).Pairwise G.adj ∧
      ∀ v, v ∈ C ↔ Relation.ReflTransGen
        (fun x y => x ∈ G.low q ∧ y ∈ G.low q ∧ G.adj x y) u v := by
  obtain ⟨bound, clique⟩ := c4_frs7_n2_low_neighbors q hq G u
  refine ⟨(card_insert_le _ _).trans (Nat.succ_le_succ bound), ?_, ?_⟩
  · intro x hx y hy hne
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (hne rfl).elim
    · exact (mem_inter.mp hy).1
    · exact G.symm.mp (mem_inter.mp hx).1
    · exact clique hx hy hne
  · intro v
    constructor
    · intro hv
      rcases mem_insert.mp hv with rfl | hv
      · exact .refl
      exact .single ⟨hu, (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩
    · intro path
      induction path with
      | refl => exact mem_insert_self _ _
      | @tail x y _ step ih =>
        obtain ⟨_, ly, hxy⟩ := step
        by_cases e : y = u
        · exact mem_insert.mpr (.inl e)
        refine mem_insert_of_mem (mem_inter.mpr ⟨?_, ly⟩)
        rcases mem_insert.mp ih with rfl | hx
        · exact hxy
        exact G.low_adjacent (lower_window_gap q hq) hu ly (Ne.symm e)
          (mem_inter.mp hx).1 (G.symm.mp hxy)

/-- Counting pairs of low neighbors gives |L|(q − 1) ≤ q² + q + 2.
At q = 4 parity rules out seven lows. At q = 5 eight would force equality
and hence a partition of the low vertices into triangles. -/
theorem c4_frs7_n2_low_card_le : (G.low q).card ≤ q + 2 := by
  have gap := lower_window_gap q hq
  have hb := G.few_low gap
  have he := Nat.even_iff.mp (c4_frs7_n2_low_nonempty_and_even q hq G).2.1
  by_contra! h
  have h5 : q ≤ 5 := by nlinarith
  obtain rfl | rfl : q = 4 ∨ q = 5 := by omega
  · omega
  · have : 3 ∣ (G.low 5).card := G.three_dvd_low gap (by omega)
    omega

theorem c4_frs7_n2_low_card_le_of_odd (odd : Odd q) : (G.low q).card ≤ q + 1 := by
  have := c4_frs7_n2_low_card_le q hq G
  have := Nat.even_iff.mp (c4_frs7_n2_low_nonempty_and_even q hq G).2.1
  have := Nat.odd_iff.mp odd
  omega

end

theorem c4_b21_n32_exact_reduction (G : C4BookGraph 32 21) :
    (∀ v, G.deg v = 5 ∨ G.deg v = 6) ∧
    2 ≤ (G.low 5).card ∧ Even (G.low 5).card ∧ (G.low 5).card ≤ 10 ∧
    (∀ u ∈ G.low 5, ∀ v ∈ G.low 5, u ≠ v → ¬G.adj u v → (G.red u ∩ G.red v).card = 0) ∧
    (∀ u ∈ G.low 5, (G.red u ∩ G.low 5).card ≤ 2) := by
  obtain ⟨_, he, hl⟩ := c4_frs7_n2_low_nonempty_and_even 5 (by decide) G
  have h6 : (G.low 5).card ≤ 6 := c4_frs7_n2_low_card_le_of_odd 5 (by decide) G (by decide)
  exact ⟨c4_frs7_n2_deg_mem 5 (by decide) G, hl, he, h6.trans (by decide),
    c4_frs7_n2_low_no_dist2 5 (by decide) G,
    fun u _ => (c4_frs7_n2_low_neighbors 5 (by decide) G u).1⟩
