import C4FRS7LowerWindowStructure

/-! Degrees and low components at order q² + q + 1 + t with q² − q + t pages. -/

open Finset

section

variable (q t : ℕ) (ht : 1 ≤ t) (hq : t + 3 ≤ q)
  (G : C4BookGraph (q ^ 2 + q + 1 + t) (q ^ 2 - q + t))

theorem c4_offset_lower_gap : q ^ 2 + q + 1 + t = q ^ 2 - q + t + 2 * q + 1 := by
  have : q ≤ q ^ 2 := by nlinarith
  omega

theorem c4_offset_lower_nonedge (u v) (hne : u ≠ v) (hn : ¬G.adj u v) :
    2 * q + (G.red u ∩ G.red v).card ≤ G.deg u + G.deg v := by
  unfold C4BookGraph.deg
  rw [← card_union_add_card_inter]
  have := G.book hne hn
  have := c4_offset_lower_gap q t
  omega

theorem c4_offset_lower_low_no_dist2 (u) (hu : u ∈ G.low q) (v) (hv : v ∈ G.low q)
    (hne : u ≠ v) (hn : ¬G.adj u v) : (G.red u ∩ G.red v).card = 0 := by
  have h := c4_offset_lower_nonedge q t G u v hne hn
  unfold C4BookGraph.deg at h
  rw [G.mem_low.mp hu, G.mem_low.mp hv] at h
  omega

theorem c4_offset_lower_low_neighbors (w : Fin (q ^ 2 + q + 1 + t)) :
    (G.red w ∩ G.low q).card ≤ 2 ∧ (↑(G.red w ∩ G.low q) : Set _).Pairwise G.adj := by
  have gap := c4_offset_lower_gap q t
  refine ⟨G.at_most_two gap w, ?_⟩
  intro u hu v hv hne
  obtain ⟨hwu, lu⟩ := mem_inter.mp hu
  obtain ⟨hwv, lv⟩ := mem_inter.mp hv
  exact G.low_adjacent gap lu lv hne (G.symm.mp hwu) (G.symm.mp hwv)

/-- Reachability inside the low subgraph is membership in the closed low neighborhood. -/
theorem c4_offset_lower_components_clique_le_3 (u) (hu : u ∈ G.low q) :
    let C := insert u (G.red u ∩ G.low q)
    C.card ≤ 3 ∧ (↑C : Set _).Pairwise G.adj ∧
      ∀ v, v ∈ C ↔ Relation.ReflTransGen
        (fun x y => x ∈ G.low q ∧ y ∈ G.low q ∧ G.adj x y) u v := by
  obtain ⟨bound, clique⟩ := c4_offset_lower_low_neighbors q t G u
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
        exact G.low_adjacent (c4_offset_lower_gap q t) hu ly (Ne.symm e)
          (mem_inter.mp hx).1 (G.symm.mp hxy)

include ht hq

/-- If d(x) < q, the blue neighborhood has minimum red degree at least q + 1.
The two-step bound first gives d(x) < t, then forces degree at least q + 2
in that neighborhood, contradicting the same bound. -/
private theorem offset_min (x : Fin (q ^ 2 + q + 1 + t)) : q ≤ (G.red x).card := by
  by_contra! h
  let S := univ \ insert x (G.red x)
  have hs : S.card + ((G.red x).card + 1) = q ^ 2 + q + 1 + t := by
    simpa only [S, card_insert_of_notMem (G.loopless x), card_univ, Fintype.card_fin] using
      card_sdiff_add_card_eq_card (subset_univ (insert x (G.red x)))
  have d (y) (hy : y ∈ S) : 2 * q ≤ (G.red y ∩ S).card + (G.red x).card := by
    obtain ⟨hne, hn⟩ := not_or.mp (mt mem_insert.mpr (mem_sdiff.mp hy).2)
    have hn' : x ∉ G.red y := mt G.symm.mp hn
    unfold S
    rw [← inter_sdiff_assoc, inter_univ, sdiff_insert_of_notMem hn']
    have hb := c4_offset_lower_nonedge q t G y x hne hn'
    unfold C4BookGraph.deg at hb
    have := card_sdiff_add_card_inter (G.red y) (G.red x)
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hw := G.walks hy (inter_subset_left (s₁ := G.red y) (s₂ := S))
  have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => q + 1)
    (g := fun z => (G.red z ∩ S).card) fun z hz => by
      have := d z (mem_inter.mp hz).2
      omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_succ] at hl
  have := d y hy
  have he : (G.red x).card < t := by
    nlinarith [Nat.mul_le_mul_right q (show q + 1 ≤ (G.red y ∩ S).card by omega)]
  nlinarith [Nat.mul_le_mul_right q (show q + 2 ≤ (G.red y ∩ S).card by omega)]

/-- At degree D the sum of neighboring degrees is at least D(q + 1) − 2.
Counting two-step walks therefore gives Dq ≤ q² + q + t + 2. -/
theorem c4_offset_lower_deg_mem (x : Fin (q ^ 2 + q + 1 + t)) :
    G.deg x = q ∨ G.deg x = q + 1 := by
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have hl := sum_le_sum (s := G.red x) (f := fun _ => q + 1)
    (g := fun y => (G.red y).card + if y ∈ G.low q then 1 else 0) fun y _ => by
      have := offset_min q t ht hq G y
      split <;> rename_i hy <;> rw [G.mem_low] at hy <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_succ, sum_add_distrib, sum_boole,
    filter_mem_eq_inter, Nat.cast_id] at hl
  have ha := (c4_offset_lower_low_neighbors q t G x).1
  have hm := offset_min q t ht hq G x
  unfold C4BookGraph.deg
  by_contra! h
  nlinarith [Nat.mul_le_mul_right q (show q + 2 ≤ (G.red x).card by omega)]

private theorem offset_degree_sum :
    (∑ x, G.deg x) + (G.low q).card = (q ^ 2 + q + 1 + t) * (q + 1) := by
  have h : ∑ x, (G.deg x + if x ∈ G.low q then 1 else 0) =
      (univ : Finset (Fin (q ^ 2 + q + 1 + t))).card * (q + 1) := by
    apply sum_const_nat
    intro x _
    split <;> rename_i hx
    · exact congrArg Nat.succ (G.mem_low.mp hx)
    · rw [add_zero]
      exact (c4_offset_lower_deg_mem q t ht hq G x).resolve_left (mt G.mem_low.mpr hx)
  simpa only [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id,
    card_univ, Fintype.card_fin] using h

theorem c4_offset_lower_handshake :
    Even ((q ^ 2 + q + 1 + t) * (q + 1) - (G.low q).card) := by
  rw [← offset_degree_sum q t ht hq G, Nat.add_sub_cancel]
  simpa only [Even, C4BookGraph.deg, inter_univ] using G.even_sum univ

theorem c4_offset_lower_parity : Even (G.low q).card ↔ Odd q ∨ Odd t := by
  have hs := offset_degree_sum q t ht hq G
  have hl : (G.low q).card ≤ (q ^ 2 + q + 1 + t) * (q + 1) := by omega
  have he := (Nat.even_sub hl).mp (c4_offset_lower_handshake q t ht hq G)
  have hp : Even (q ^ 2 + q) := by
    rw [sq, ← Nat.mul_succ]
    exact Nat.even_mul_succ_self q
  rw [← he, Nat.even_mul, Nat.even_add, Nat.even_add_one, Nat.even_add_one,
    ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
  tauto

theorem c4_offset_lower_parity_even_q_even_t (eq : Even q) (et : Even t) :
    Odd (G.low q).card ∧ (G.low q).Nonempty ∧ 1 ≤ (G.low q).card := by
  have ho : Odd (G.low q).card := by
    rw [← Nat.not_even_iff_odd, c4_offset_lower_parity q t ht hq G]
    exact not_or.mpr ⟨Nat.not_odd_iff_even.mpr eq, Nat.not_odd_iff_even.mpr et⟩
  have pos : 0 < (G.low q).card := by have := Nat.odd_iff.mp ho; omega
  exact ⟨ho, card_pos.mp pos, pos⟩

theorem c4_offset_lower_parity_odd_t (ot : Odd t) : Even (G.low q).card :=
  (c4_offset_lower_parity q t ht hq G).mpr (.inr ot)

end

/-- For x in S, a center outside U already accounts for k points of S.
Count ordered pairs in S through U using d² + 6 ≥ 5d at each vertex of U. -/
private theorem offset_pair_count {N n : ℕ} (G : C4BookGraph N n)
    (S U : Finset (Fin N)) (k : ℕ)
    (center : ∀ x ∈ S, ∃ a ∈ G.red x, a ∉ U ∧ k ≤ (G.red a ∩ S).card) :
    4 * (∑ x ∈ S, (G.red x ∩ U).card) + S.card * k ≤ S.card * S.card + 6 * U.card := by
  let d (y) := (G.red y ∩ S).card
  have row (x) (hx : x ∈ S) :
      (∑ y ∈ G.red x ∩ U, d y) + k ≤ (G.red x ∩ U).card + S.card := by
    obtain ⟨a, ha, hn, hk⟩ := center x hx
    have hu : a ∉ G.red x ∩ U := fun h => hn (mem_inter.mp h).2
    have h := G.walks hx (insert_subset ha (inter_subset_left (s₂ := U)))
    rw [sum_insert hu, card_insert_of_notMem hu] at h
    unfold d
    omega
  have sq : ∑ x ∈ S, ∑ y ∈ G.red x ∩ U, d y = ∑ y ∈ U, d y * d y := by
    calc
      _ = ∑ y ∈ U, ∑ _x ∈ G.red y ∩ S, d y := sum_comm' fun x y => by
        simp only [mem_inter, G.symm (x := x) (y := y)]
        tauto
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, d]
  have upper := sum_le_sum row
  rw [sum_add_distrib, sq, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_id, G.exchange] at upper
  have lower := sum_le_sum (s := U) (f := fun y => 5 * d y)
    (g := fun y => d y * d y + 6) fun y _ => by
      rcases le_or_gt (d y) 2 with h | h <;> nlinarith
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at lower
  rw [G.exchange]
  unfold d at lower upper
  omega

section

variable (q t : ℕ) (ht : 1 ≤ t) (hq : t + 3 ≤ q)
  (G : C4BookGraph (q ^ 2 + q + 1 + t) (q ^ 2 - q + t))

/-- A high neighbor of a low triangle has just one low neighbor. -/
private theorem offset_unique_low {a x} (ha : a ∈ G.low q) (two : 1 < (G.red a ∩ G.low q).card)
    (hx : x ∈ G.red a \ G.low q) : G.red x ∩ G.low q = {a} := by
  obtain ⟨hxa, high⟩ := mem_sdiff.mp hx
  ext b
  rw [mem_inter, mem_singleton]
  refine ⟨fun h => ?_, fun e => e.symm ▸ ⟨G.symm.mp hxa, ha⟩⟩
  by_contra ne
  have hab := G.low_adjacent (c4_offset_lower_gap q t) ha h.2 (Ne.symm ne) hxa (G.symm.mp h.1)
  obtain ⟨c, hc, cb⟩ := exists_mem_ne two b
  have hbc := (c4_offset_lower_low_neighbors q t G a).2 (mem_inter.mpr ⟨hab, h.2⟩) hc (Ne.symm cb)
  have eq := card_le_one.mp (G.c4 ne) x (mem_inter.mpr ⟨G.symm.mp h.1, hxa⟩)
    c (mem_inter.mpr ⟨hbc, (mem_inter.mp hc).1⟩)
  exact high (eq.symm ▸ (mem_inter.mp hc).2)

include ht hq

/-- Each vertex of a low triangle has a separate block of q − 2 high neighbors.
For odd q the matching in each block misses at least one vertex. -/
private theorem offset_triangle_bound (odd : Odd q) (C : Finset (Fin (q ^ 2 + q + 1 + t)))
    (low : C ⊆ G.low q) (size : C.card = 3) (clique : (↑C : Set _).Pairwise G.adj) :
    (G.low q).card ≤ t + 5 := by
  let B := fun a => G.red a \ G.low q
  let S := C.biUnion B
  let U := (univ \ G.low q) \ S
  have gap := c4_offset_lower_gap q t
  have inside (a) (ha : a ∈ C) : C.erase a = G.red a ∩ G.low q := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨ne, hx⟩ := mem_erase.mp hx
      exact mem_inter.mpr ⟨clique ha hx ne.symm, low hx⟩
    · rw [card_erase_of_mem ha, size]
      exact G.at_most_two gap a
  have block (a) (ha : a ∈ C) : (B a).card = q - 2 := by
    have h := card_sdiff_add_card_inter (G.red a) (G.low q)
    rw [← inside a ha, card_erase_of_mem ha, size, G.mem_low.mp (low ha)] at h
    unfold B
    omega
  have unique (a) (ha : a ∈ C) (x) (hx : x ∈ B a) : G.red x ∩ G.low q = {a} :=
    offset_unique_low q t G (low ha) (by rw [← inside a ha, card_erase_of_mem ha, size]; decide) hx
  have disj : (↑C : Set _).PairwiseDisjoint B := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun x hx hy =>
      ne (singleton_inj.mp ((unique a ha x hx).symm.trans (unique b hb x hy)))
  have sc : S.card = 3 * (q - 2) := by
    unfold S
    rw [card_biUnion disj, sum_const_nat block, size]
  have sub : S ⊆ univ \ G.low q := by
    intro x hx
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have uc : U.card + S.card + (G.low q).card = q ^ 2 + q + 1 + t := by
    unfold U
    rw [card_sdiff_add_card_eq_card sub, card_sdiff_add_card_eq_card (subset_univ _),
      card_univ, Fintype.card_fin]
  have upper := offset_pair_count G S U (q - 2) (by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    refine ⟨a, G.symm.mp (mem_sdiff.mp hxa).1,
      fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (low ha), ?_⟩
    rw [← block a ha]
    exact card_le_card fun y hy => mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_biUnion.mpr ⟨a,ha,hy⟩⟩)
  have internal (a) (ha : a ∈ C) : ∑ x ∈ B a, (G.red x ∩ S).card ≤ q - 3 := by
    have same (x) (hx : x ∈ B a) : G.red x ∩ S = G.red x ∩ B a := by
      ext y
      rw [mem_inter, mem_inter]
      refine and_congr_right fun hy => ?_
      refine ⟨fun h => ?_, fun h => mem_biUnion.mpr ⟨a, ha, h⟩⟩
      obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp h
      by_cases e : a = b
      · exact e.symm ▸ hyb
      have ne : x ≠ b := fun he => (mem_sdiff.mp hx).2 (he ▸ low hb)
      have eq := card_le_one.mp (G.c4 ne) y (mem_inter.mpr ⟨hy, (mem_sdiff.mp hyb).1⟩)
        a (mem_inter.mpr ⟨G.symm.mp (mem_sdiff.mp hx).1, clique hb ha (Ne.symm e)⟩)
      exact ((mem_sdiff.mp hyb).2 (eq ▸ low ha)).elim
    rw [sum_congr rfl fun x hx => congrArg card (same x hx)]
    have cap := sum_le_card_nsmul (B a) (fun x => (G.red x ∩ B a).card) 1 fun x hx =>
      (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
        (G.c4 (show x ≠ a from fun e => (mem_sdiff.mp hx).2 (e ▸ low ha)))
    rw [nsmul_eq_mul, Nat.cast_id, mul_one, block a ha] at cap
    obtain ⟨m, hm⟩ := G.even_sum (B a)
    have := Nat.odd_iff.mp odd
    omega
  have bound : ∑ x ∈ S, (G.red x ∩ S).card ≤ 3 * (q - 3) := by
    unfold S
    rw [sum_biUnion disj]
    simpa only [nsmul_eq_mul, Nat.cast_id, size] using sum_le_card_nsmul C _ _ internal
  have row (x) (hx : x ∈ S) : (G.red x ∩ U).card + (G.red x ∩ S).card = q := by
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    have dx := (c4_offset_lower_deg_mem q t ht hq G x).resolve_left
      (mt G.mem_low.mpr (mem_sdiff.mp hxa).2)
    have p := card_sdiff_add_card_inter (G.red x) (G.low q)
    rw [unique a ha x hxa, card_singleton, show (G.red x).card = q + 1 from dx] at p
    have eq : (G.red x \ G.low q) ∩ S = G.red x ∩ S := by
      ext y
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_sdiff.mp (sub h.2)).2⟩, h.2⟩⟩
    unfold U
    rw [← inter_sdiff_assoc, ← inter_sdiff_assoc, inter_univ, ← eq, card_sdiff_add_card_inter]
    omega
  have total := sum_const_nat row
  rw [sum_add_distrib, sc] at total
  rw [sc] at upper uc
  have h2 : q - 2 + 2 = q := by omega
  have h3 : q - 3 + 3 = q := by omega
  nlinarith only [upper, uc, bound, total, h2, h3, congrArg (fun z : ℕ => z ^ 2) h2,
    congrArg (fun z : ℕ => (q - 2) * z) h2]

/-- For odd q, parity rules out q + 2 lows. More would require a low triangle. -/
theorem c4_offset_lower_card_le_of_odd (odd : Odd q) : (G.low q).card ≤ q + 1 := by
  have he := Nat.even_iff.mp ((c4_offset_lower_parity q t ht hq G).mpr (.inl odd))
  have ho := Nat.odd_iff.mp odd
  by_contra! h
  have many : q + 3 ≤ (G.low q).card := by omega
  have tri : ∃ a ∈ G.low q, 1 < (G.red a ∩ G.low q).card := by
    by_contra! hsmall
    have cap := sum_le_card_nsmul (G.low q) (G.lowDegree q) 1 hsmall
    rw [nsmul_eq_mul, Nat.cast_id, mul_one] at cap
    have pairs := G.low_pairs (c4_offset_lower_gap q t)
    nlinarith
  obtain ⟨a, ha, htwo⟩ := tri
  have upper := (c4_offset_lower_low_neighbors q t G a).1
  have size : (insert a (G.red a ∩ G.low q)).card = 3 := by
    rw [card_insert_of_notMem (by simp [G.loopless])]
    omega
  have sub : insert a (G.red a ∩ G.low q) ⊆ G.low q := insert_subset ha inter_subset_right
  have clique := (c4_offset_lower_components_clique_le_3 q t G a ha).2.1
  have := offset_triangle_bound q t ht hq G odd _ sub size clique
  omega

/-- The incidence estimate permits q + 3 only at even q and even t with
q = t + 4. In that case equality forces a partition into low triangles. -/
theorem c4_offset_lower_card_cases :
    (G.low q).card ≤ q + 2 ∨
      ((G.low q).card = q + 3 ∧ Even q ∧ Even t ∧ q = t + 4 ∧ 3 ∣ q) := by
  by_cases h : (G.low q).card ≤ q + 2
  · exact .inl h
  have eq : Even q := by
    rw [← Nat.not_odd_iff_even]
    exact fun ho => h ((c4_offset_lower_card_le_of_odd q t ht hq G ho).trans (by omega))
  have gap := c4_offset_lower_gap q t
  have hb := G.few_low gap
  have count : (G.low q).card = q + 3 := by
    have : (G.low q).card < q + 4 := by
      by_contra! big
      nlinarith
    omega
  have et : Even t := by
    rw [← Nat.not_odd_iff_even]
    intro ot
    have := Nat.even_iff.mp (c4_offset_lower_parity_odd_t q t ht hq G ot)
    have := Nat.even_iff.mp eq
    omega
  have same : q = t + 4 := by
    rw [count] at hb
    have : q ≤ t + 4 := by nlinarith
    have := Nat.even_iff.mp eq
    have := Nat.even_iff.mp et
    omega
  have dvd := G.three_dvd_low gap (by rw [count]; nlinarith)
  exact .inr ⟨count, eq, et, same, by omega⟩

theorem c4_offset_lower_card_le : (G.low q).card ≤ q + t + 1 := by
  rcases c4_offset_lower_card_cases q t ht hq G with h | ⟨h, _, et, _⟩
  · omega
  · have := Nat.even_iff.mp et
    omega

/-- In the exceptional case the low triangles cover every high vertex exactly once. -/
theorem c4_offset_lower_card_eq (count : (G.low q).card = q + 3) :
    (∀ a ∈ G.low q, (G.red a ∩ G.low q).card = 2) ∧
    (∀ x ∉ G.low q, (G.red x ∩ G.low q).card = 1) := by
  have gap := c4_offset_lower_gap q t
  have same := ((c4_offset_lower_card_cases q t ht hq G).resolve_left (by omega)).2.2.2.1
  have sat : (G.low q).card * q = q ^ 2 + q + 1 + t + (G.low q).card := by
    rw [count]
    nlinarith
  have two : ∀ a ∈ G.low q, G.lowDegree q a = 2 := by
    have cap (a) (_ : a ∈ G.low q) := G.at_most_two gap a
    apply (sum_eq_sum_iff_of_le cap).mp
    refine le_antisymm (sum_le_sum cap) ?_
    rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    have := G.low_pairs gap
    omega
  have cap (x) (hx : x ∈ (G.low q)ᶜ) : G.lowDegree q x ≤ 1 := by
    unfold C4BookGraph.lowDegree
    by_cases h : (G.red x ∩ G.low q).Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨hxa, la⟩ := mem_inter.mp ha
      rw [offset_unique_low q t G la (show 1 < G.lowDegree q a by rw [two a la]; decide)
        (mem_sdiff.mpr ⟨G.symm.mp hxa, mem_compl.mp hx⟩), card_singleton]
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      decide
  have one : ∀ x ∈ (G.low q)ᶜ, G.lowDegree q x = 1 := by
    apply (sum_eq_sum_iff_of_le cap).mp
    have h := sum_compl_add_sum (G.low q) (G.lowDegree q)
    rw [sum_const_nat two, G.incidences] at h
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_compl, Fintype.card_fin]
    omega
  exact ⟨two, fun x hx => one x (mem_compl.mpr hx)⟩

end

/-- Separation, local adjacency and connected components of the degree-q vertices. -/
abbrev C4BookGraph.LowStructure {N n : ℕ} (G : C4BookGraph N n) (q : ℕ) : Prop :=
  (∀ u ∈ G.low q, ∀ v ∈ G.low q, u ≠ v → ¬G.adj u v → (G.red u ∩ G.red v).card = 0) ∧
  (∀ w, (G.red w ∩ G.low q).card ≤ 2 ∧ (↑(G.red w ∩ G.low q) : Set _).Pairwise G.adj) ∧
  (∀ u ∈ G.low q, let C := insert u (G.red u ∩ G.low q)
    C.card ≤ 3 ∧ (↑C : Set _).Pairwise G.adj ∧
      ∀ v, v ∈ C ↔ Relation.ReflTransGen
        (fun x y => x ∈ G.low q ∧ y ∈ G.low q ∧ G.adj x y) u v)

theorem c4_offset_lower_structure (q t : ℕ)
    (G : C4BookGraph (q ^ 2 + q + 1 + t) (q ^ 2 - q + t)) : G.LowStructure q :=
  ⟨c4_offset_lower_low_no_dist2 q t G, c4_offset_lower_low_neighbors q t G,
    c4_offset_lower_components_clique_le_3 q t G⟩

theorem c4_b32_n45_exact_reduction (G : C4BookGraph 45 32) :
    (∀ v, G.deg v = 6 ∨ G.deg v = 7) ∧ Odd (G.low 6).card ∧
    1 ≤ (G.low 6).card ∧ (G.low 6).card ≤ 9 ∧ G.LowStructure 6 ∧
    ((G.low 6).card = 9 →
      (∀ a ∈ G.low 6, (G.red a ∩ G.low 6).card = 2) ∧
      (∀ x ∉ G.low 6, (G.red x ∩ G.low 6).card = 1)) := by
  obtain ⟨odd, _, pos⟩ :=
    c4_offset_lower_parity_even_q_even_t 6 2 (by decide) (by decide) G (by decide) (by decide)
  exact ⟨c4_offset_lower_deg_mem 6 2 (by decide) (by decide) G, odd, pos,
    c4_offset_lower_card_le 6 2 (by decide) (by decide) G, c4_offset_lower_structure 6 2 G,
    c4_offset_lower_card_eq 6 2 (by decide) (by decide) G⟩

theorem c4_b58_n75_exact_reduction (G : C4BookGraph 75 58) :
    (∀ v, G.deg v = 8 ∨ G.deg v = 9) ∧ Odd (G.low 8).card ∧
    1 ≤ (G.low 8).card ∧ (G.low 8).card ≤ 9 ∧ G.LowStructure 8 := by
  obtain ⟨odd, _, pos⟩ :=
    c4_offset_lower_parity_even_q_even_t 8 2 (by decide) (by decide) G (by decide) (by decide)
  refine ⟨c4_offset_lower_deg_mem 8 2 (by decide) (by decide) G, odd, pos, ?_,
    c4_offset_lower_structure 8 2 G⟩
  have h : (G.low 8).card ≤ 10 :=
    (c4_offset_lower_card_cases 8 2 (by decide) (by decide) G).resolve_right
      (fun e => absurd e.2.2.2.1 (by decide))
  have := Nat.odd_iff.mp odd
  omega

theorem c4_b59_n76_exact_reduction (G : C4BookGraph 76 59) :
    (∀ v, G.deg v = 8 ∨ G.deg v = 9) ∧ Even (G.low 8).card ∧
    (G.low 8).card ≤ 10 ∧ G.LowStructure 8 :=
  ⟨c4_offset_lower_deg_mem 8 3 (by decide) (by decide) G,
    c4_offset_lower_parity_odd_t 8 3 (by decide) (by decide) G (by decide),
    (c4_offset_lower_card_cases 8 3 (by decide) (by decide) G).resolve_right
      (fun e => absurd e.2.2.2.1 (by decide)), c4_offset_lower_structure 8 3 G⟩
