import InfiniteC4Books
import C4OddBooks

/-! Line deletions in the characteristic-two orthogonal polarity graph,
and a separate 55-vertex coloring for the book with 41 pages. -/

open Finset

private theorem fromMinDegree {V : Type*} [DecidableEq V] {N n d : ℕ}
    (S : Finset V) (R : V → Finset V) (size : S.card = N)
    (irr : ∀ x, x ∉ R x) (sym : ∀ {x y}, y ∈ R x ↔ x ∈ R y)
    (cap : ∀ {x y}, x ≠ y → (R x ∩ R y).card ≤ 1)
    (deg : ∀ x ∈ S, d ≤ (R x ∩ S).card) (gap : N ≤ n + 2 * d) :
    Nonempty (C4BookGraph N n) := by
  refine C4BookGraph.of_finset S R size irr sym cap ?_
  intro x hx y hy ne _
  rw [union_inter_distrib_right]
  have := deg x hx
  have := deg y hy
  have := (card_le_card (inter_subset_inter
    (inter_subset_left (s₂ := S)) (inter_subset_left (s₂ := S)))).trans (cap ne)
  have := card_union_add_card_inter (R x ∩ S) (R y ∩ S)
  omega

namespace OrthogonalPolarity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/- In the two charts, the absolute points are [1:0:b] and the omitted
[0:0:1]. Their polars through the nucleus give the classes indexed by
some b and none, respectively. In either chart u = 0 is excluded. -/
private def pointOn : Option F → F → Point F
  | none, u => .inr u
  | some b, u => .inl (u, b)

private def part (i : Option F) : Finset (Point F) :=
  (univ.erase 0).image (pointOn i)

private theorem mem_part {i : Option F} {x : Point F} :
    x ∈ part i ↔ ∃ u ≠ 0, pointOn i u = x := by simp [part]

private theorem part_size (i : Option F) :
    (part i).card = Fintype.card F - 1 := by
  rw [part, card_image_of_injective, card_erase_of_mem (mem_univ _), card_univ]
  cases i <;> simp [Function.Injective, pointOn]

private theorem unique_part {i j : Option F} {x : Point F}
    (hi : x ∈ part i) (hj : x ∈ part j) : i = j := by
  obtain ⟨u, _, rfl⟩ := mem_part.mp hi
  obtain ⟨v, _, h⟩ := mem_part.mp hj
  cases i <;> cases j <;> simp_all [pointOn]

private theorem size_parts (I : Finset (Option F)) :
    (I.biUnion part).card = (Fintype.card F - 1) * I.card := by
  rw [card_biUnion (pairwiseDisjoint_iff.mpr ?_)]
  · simp [part_size, Nat.mul_comm]
  rintro i _ j _ ⟨x, hx⟩
  exact unique_part (mem_inter.mp hx).1 (mem_inter.mp hx).2

variable [CharP F 2]

/-- Coordinate of the neighbor in a different class. -/
private def hit : Option F → Option F → F → F
  | some b, some c, u => (b + c) / u
  | _, _, u => u

omit [Fintype F] [DecidableEq F] in
private theorem hit_ne_zero {i j : Option F} (h : j ≠ i) {u : F} (hu : u ≠ 0) :
    hit i j u ≠ 0 := by
  cases i <;> cases j <;> try exact hu
  apply div_ne_zero _ hu
  simpa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq, ne_comm] using h

private theorem incidence (i j : Option F) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    pointOn j v ∈ red (pointOn i u) ↔ j ≠ i ∧ v = hit i j u := by
  cases i <;> cases j <;> simp [red, pointOn, hit, CharTwo.neg_eq]
  rename_i b c
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq, eq_div_iff hu, mul_comm v u]
  have h : b + c = u * v → c ≠ b := by
    rintro e rfl
    exact mul_ne_zero hu hv (e.symm.trans (CharTwo.add_self_eq_zero _))
  grind

private theorem degree_part {i : Option F} {x : Point F} (hx : x ∈ part i)
    (j : Option F) : (red x ∩ part j).card = if j ≠ i then 1 else 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_part.mp hx
  split
  · rename_i h
    apply card_eq_one.mpr
    refine ⟨pointOn j (hit i j u), ?_⟩
    ext y
    rw [mem_inter, mem_part, mem_singleton]
    constructor
    · rintro ⟨he, v, hv, rfl⟩
      rw [((incidence i j hu hv).mp he).2]
    · rintro rfl
      have hv := hit_ne_zero h hu
      exact ⟨(incidence i j hu hv).mpr ⟨h, rfl⟩, _, hv, rfl⟩
  · rename_i h
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨he, hy⟩ := mem_inter.mp hy
    obtain ⟨v, hv, rfl⟩ := mem_part.mp hy
    exact h ((incidence i j hu hv).mp he).1

/-- Keeping any collection of whole classes gives a regular induced graph. -/
private theorem degree_parts {I : Finset (Option F)} {x : Point F}
    (hx : x ∈ I.biUnion part) : (red x ∩ I.biUnion part).card = I.card - 1 := by
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  rw [inter_biUnion, card_biUnion (pairwiseDisjoint_iff.mpr ?_)]
  · simp_rw [degree_part hxi]
    rw [← card_filter, filter_ne', card_erase_of_mem hi]
  rintro j _ k _ ⟨y, hy⟩
  obtain ⟨hj, hk⟩ := mem_inter.mp hy
  exact unique_part (mem_inter.mp hj).2 (mem_inter.mp hk).2

/-- Deleting any subset of a single class costs each vertex at most one edge. -/
private theorem partial_degree {I : Finset (Option F)} {x : Point F}
    {j : Option F} {D : Finset (Point F)} (hD : D ⊆ part j)
    (hx : x ∈ I.biUnion part \ D) :
    (red x ∩ (I.biUnion part \ D)).card = I.card - 1 ∨
    (red x ∩ (I.biUnion part \ D)).card = I.card - 2 := by
  have hx' := (mem_sdiff.mp hx).1
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx'
  have loss : ((red x ∩ I.biUnion part) ∩ D).card ≤ 1 := by
    refine (card_le_card (inter_subset_inter inter_subset_left hD)).trans ?_
    rw [degree_part hi]
    split <;> decide
  have := card_inter_add_card_sdiff (red x ∩ I.biUnion part) D
  rw [inter_sdiff_assoc, degree_parts hx'] at this
  omega

end OrthogonalPolarity

open OrthogonalPolarity

/-- Keep any Q + 1 - r classes of the polarity graph of order Q = 2^a. -/
theorem r_c4_book_pow2_r_lines_ge (a r : ℕ) (ha : 3 ≤ a) (hr : r < 2^a) :
    Nonempty (C4BookGraph ((2^a - 1) * (2^a + 1 - r))
      ((2^a - 1) * (2^a + 1 - r) - 2 * (2^a - r))) := by
  classical
  let F := GaloisField 2 a
  let _ := Fintype.ofFinite F
  have size : Fintype.card F = 2^a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (by omega)]
  have count : 2^a + 1 - r ≤ (univ : Finset (Option F)).card := by
    rw [card_univ, Fintype.card_option, size]
    omega
  obtain ⟨I, _, hI⟩ := exists_subset_card_eq count
  refine fromMinDegree (d := 2^a - r) (I.biUnion part) red ?_ loopless symm c4 ?_ ?_
  · rw [size_parts, size, hI]
  · intro x hx
    rw [degree_parts hx, hI]
    omega
  · omega

/-- With one whole class deleted the remaining graph is (2^a - 1)-regular. -/
theorem r_c4_book_mersenne_sub0_ge (a : ℕ) (ha : 3 ≤ a) :
    Nonempty (C4BookGraph ((2^a - 1)^2 + (2^a - 1)) ((2^a - 1)^2 - (2^a - 1))) := by
  have h : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have g := r_c4_book_pow2_r_lines_ge a 1 ha (by omega)
  have size : (2^a - 1) * (2^a + 1 - 1) = (2^a - 1)^2 + (2^a - 1) := by
    rw [sq, ← Nat.mul_succ]
    congr 1
    omega
  rw [size, show (2^a - 1)^2 + (2^a - 1) - 2 * (2^a - 1) =
    (2^a - 1)^2 - (2^a - 1) by omega] at g
  exact g

/-- No prime-power assumption on the Mersenne number is needed. -/
theorem r_c4_book_mersenne_sub0_exact (a : ℕ) (ha : 3 ≤ a) :
    IsExactC4Book ((2^a - 1)^2 - (2^a - 1)) ((2^a - 1)^2 + (2^a - 1) + 1) := by
  have h : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  exact ⟨r_c4_book_mersenne_sub0_ge a ha, r_c4_book_sub0_le _ (by omega)⟩

theorem r_c4_b210_eq_241 : IsExactC4Book 210 241 :=
  r_c4_book_mersenne_sub0_exact 4 (by decide)

theorem r_c4_b3906_eq_4033 : IsExactC4Book 3906 4033 :=
  r_c4_book_mersenne_sub0_exact 6 (by decide)

theorem r_c4_b64770_eq_65281 : IsExactC4Book 64770 65281 :=
  r_c4_book_mersenne_sub0_exact 8 (by decide)

theorem r_c4_b37_ge_50 : Nonempty (C4BookGraph 49 37) :=
  r_c4_book_pow2_r_lines_ge 3 2 (by decide) (by decide)

/-- Removing k points on one line leaves minimum degree at least Q - 1. -/
theorem r_c4_book_pow2_partial_line_ge (a k : ℕ) (ha : 3 ≤ a)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2^a - 1) :
    Nonempty (C4BookGraph ((2^a)^2 - 1 - k) ((2^a)^2 - 2 * 2^a + 1 - k)) := by
  classical
  let F := GaloisField 2 a
  let _ := Fintype.ofFinite F
  have size : Fintype.card F = 2^a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (by omega)]
  let I := (univ : Finset (Option F))
  have hI : I.card = 2^a + 1 := by rw [card_univ, Fintype.card_option, size]
  have room : k ≤ (part (none : Option F)).card := by rw [part_size, size]; exact hk2
  obtain ⟨D, hD, kD⟩ := exists_subset_card_eq room
  have sub : D ⊆ I.biUnion part :=
    fun x hx => mem_biUnion.mpr ⟨none, mem_univ _, hD hx⟩
  refine fromMinDegree (d := 2^a - 1) (I.biUnion part \ D) red ?_ loopless symm c4 ?_ ?_
  · rw [card_sdiff_of_subset sub, size_parts, size, hI, kD, Nat.sub_mul, Nat.one_mul,
      Nat.mul_add, Nat.mul_one, sq]
    omega
  · intro x hx
    have := partial_degree hD hx
    omega
  · omega

theorem r_c4_b46_ge_61 : Nonempty (C4BookGraph 60 46) :=
  r_c4_book_pow2_partial_line_ge 3 3 (by decide) (by decide) (by decide)

theorem r_c4_b45_ge_60 : Nonempty (C4BookGraph 59 45) :=
  r_c4_book_pow2_partial_line_ge 3 4 (by decide) (by decide) (by decide)

theorem r_c4_b44_ge_59 : Nonempty (C4BookGraph 58 44) :=
  r_c4_book_pow2_partial_line_ge 3 5 (by decide) (by decide) (by decide)

theorem r_c4_b43_ge_58 : Nonempty (C4BookGraph 57 43) :=
  r_c4_book_pow2_partial_line_ge 3 6 (by decide) (by decide) (by decide)

namespace Book41

/-- Row i encodes the neighbors of vertex i in increasing bit order. -/
private def neighbors (N : ℕ) (rows : List ℕ) (i : Fin N) : Finset (Fin N) :=
  univ.filter fun j => (rows.getD i.val 0).testBit j.val

private def weight (N r : ℕ) := ((List.range N).filter r.testBit).length

private theorem degree {N : ℕ} (rows : List ℕ) (i : Fin N) :
    (neighbors N rows i).card = weight N (rows.getD i.val 0) := by
  unfold weight
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro j hj
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr j.isLt, (mem_filter.mp hj).2⟩)
  · intro j hj
    obtain ⟨h, b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    exact ⟨⟨j, List.mem_range.mp h⟩, mem_filter.mpr ⟨mem_univ _, b⟩, rfl⟩

/-- For distinct rows the intersection mask must vanish after clearing
its least significant set bit. -/
private def valid (N d : ℕ) (rows : List ℕ) : Bool :=
  let r := fun i => rows.getD i 0
  let V := List.range N
  V.all fun i => !(r i).testBit i && decide (d ≤ weight N (r i)) &&
    V.all fun j =>
      let t := r i &&& r j
      ((r i).testBit j == (r j).testBit i) && (i == j || (t &&& (t - 1)) == 0)

private theorem realize {N n d : ℕ} {rows : List ℕ}
    (gap : N ≤ n + 2 * d) (good : valid N d rows) :
    Nonempty (C4BookGraph N n) := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at good
  let R := neighbors N rows
  have sym {i j : Fin N} : j ∈ R i ↔ i ∈ R j := by
    simp only [R, neighbors, mem_filter, mem_univ, true_and, (good i i.isLt).2 j j.isLt |>.1]
  have irr (i : Fin N) : i ∉ R i := by
    exact fun h => Bool.false_ne_true ((good i i.isLt).1.1.symm.trans (mem_filter.mp h).2)
  have cap {i j : Fin N} (hne : i ≠ j) : (R i ∩ R j).card ≤ 1 := by
    let t := rows.getD i 0 &&& rows.getD j 0
    have bit (k : Fin N) (hk : k ∈ R i ∩ R j) : t.testBit k = true := by
      unfold t
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(mem_filter.mp (mem_inter.mp hk).1).2, (mem_filter.mp (mem_inter.mp hk).2).2⟩
    refine card_le_one.mpr fun k hk l hl => ?_
    have a := bit k hk
    have b := bit l hl
    have nz : t ≠ 0 := by intro hz; simp [hz] at a
    have one := ((good i i.isLt).2 j j.isLt).2.resolve_left (mt Fin.ext hne)
    obtain ⟨p, hp⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo nz).mp one
    simp only [hp, Nat.testBit_two_pow, decide_eq_true_eq] at a b
    exact Fin.ext (a.symm.trans b)
  refine fromMinDegree univ R (by simp) irr sym cap ?_ gap
  intro i _
  rw [inter_univ, show R i = neighbors N rows i from rfl, degree]
  exact (good i i.isLt).1.2

/-- Adjacency rows in the vertex order of C4_B_41_n55.g6. -/
private def rows41 : List ℕ :=
  [0x01020010408102, 0x00000000007f01, 0x02084104200080, 0x10040048040110, 0x20101400020108,
   0x04210022100100, 0x08802200880100, 0x40408081010104, 0x000000000000fb, 0x40810008204002,
   0x08104082000802, 0x04082041020402, 0x20400204102002, 0x10208100081002, 0x02041020810202,
   0x3f000000000001, 0x01042080104080, 0x01201001200810, 0x01404028080008, 0x01088400842040,
   0x01110044011020, 0x01800102020204, 0x000007d0000001, 0x02100011084040, 0x10010010820880,
   0x20048010200420, 0x08080018101004, 0x40202014040208, 0x0000000fc00001, 0x04401100044020,
   0x02808000500808, 0x08200400410480, 0x10102020602004, 0x44044000401040, 0x20090080480010,
   0x00fe0000000000, 0x08028020024010, 0x20020108010840, 0x02030200040404, 0x40021042082080,
   0x10024401100220, 0x0001f800000001, 0x10000a02014008, 0x04000c04080804, 0x40000900900410,
   0x02000888022020, 0x20800820041080, 0x08400840200240, 0x000000003f8001, 0x2020404080c004,
   0x40080220008820, 0x10801084008440, 0x0805010100a008, 0x02402402009010, 0x04108208000280]

end Book41

theorem r_c4_b41_ge_56 : Nonempty (C4BookGraph 55 41) :=
  Book41.realize (d := 7) (rows := Book41.rows41) (by decide) (by decide +kernel)

theorem r_c4_b41_le_56 : C4BookGraph 56 41 → False :=
  r_c4_book_sub1_le 7 (by decide)

theorem r_c4_b41_eq_56 : IsExactC4Book 41 56 :=
  ⟨r_c4_b41_ge_56, r_c4_b41_le_56⟩
