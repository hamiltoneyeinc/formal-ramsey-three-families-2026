import BookSRGAndVarianceBounds

open UniversalCompass Finset Filter Topology

set_option maxHeartbeats 1200000

/-! At the gap-three boundary, each squared deviation is at least nine. -/

theorem gap3_degrees_and_exact (m : ℕ) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 7) m (m + 3)) :
    (∀ v, G.deg v = 2 * (m : ℤ) + 2 ∨ G.deg v = 2 * (m : ℤ) + 3) ∧
    (∀ i j, G.E i j = 0) ∧
    ∀ i j, i ≠ j →
      (G.A i j = 1 → G.A2 i j = (m : ℤ) - 1) ∧
      (G.A i j = 0 →
        (∑ k, if k ≠ i ∧ k ≠ j ∧ G.A i k = 0 ∧ G.A k j = 0 then (1 : ℤ) else 0) =
          (m : ℤ) + 2) := by
  let f (v) := 6 * G.deg v - 3 * (4 * (m : ℤ) + 7 - 1) + 3
  have hb := book_goodman_variance_bound _ _ _ G
  push_cast at hb
  rw [show 4*(m : ℤ) + 7 - 2*(m + (m + (3 : ℤ))) - 1 = 0 by ring,
    mul_zero, zero_add, add_sub_cancel_left] at hb
  have hu : (∑ v, f v ^ 2) ≤ ∑ _v : Fin (4*m + 7), (3 : ℤ) ^ 2 := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hb
  have hl (v) (_ : v ∈ univ) : (3 : ℤ) ^ 2 ≤ f v ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (by decide : (0 : ℤ) ≤ 3), le_abs]
    unfold f
    omega
  have hd (v) : G.deg v = 2 * (m : ℤ) + 2 ∨ G.deg v = 2 * (m : ℤ) + 3 := by
    have he := (sum_eq_sum_iff_of_le hl).mp (le_antisymm (sum_le_sum hl) hu) v (mem_univ v)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> unfold f at h <;> omega
  have hp (v) : G.deg v = (m : ℤ) + ↑(m+3) ∨ 3*G.deg v = 4*(m : ℤ) + 2*↑(m+3) := by
    have := hd v
    omega
  refine ⟨hd, book_boundary_exact G (by omega) hp, fun i j hij => ?_⟩
  have hc := book_boundary_counts G (by omega) hp i j hij
  rw [show (↑(m+3) : ℤ) - 1 = (m : ℤ) + 2 by omega] at hc
  exact hc

private theorem even_degree_sum {N m n : ℕ} (G : BookGraph N m n) : Even (∑ v, G.deg v) := by
  let f (i j : Fin N) := if i < j then G.A i j else 0
  have split_edge (i j) : G.A i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, not_lt.mpr h.le]
    · subst j
      simp [f, G.loopless]
    · simp [f, h, not_lt.mpr h.le, G.symm i j]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  simp only [BookGraph.deg, split_edge, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]

/-- The excess over the lower degree counts the vertices of higher degree.
At any such vertex the cut identity counts all but one of them twice. -/
theorem gap3_unconditional_forces_regular (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 7) m (m + 3)) : ∀ v, G.deg v = 2 * (m : ℤ) + 2 := by
  obtain ⟨hd, he, _⟩ := gap3_degrees_and_exact m hm G
  let p := 2 * (m : ℤ) + 2
  have ht : Even (G.T p) := by
    obtain ⟨k, hk⟩ := even_degree_sum G
    refine ⟨k - (4 * (m : ℤ) + 7) * (m + 1), ?_⟩
    simp only [BookGraph.T, BookGraph.x, sum_sub_distrib, hk, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, p]
    ring
  intro v
  rcases hd v with h | h
  · exact h
  have hx : G.x p v = 1 := by unfold BookGraph.x p; omega
  have hw : G.w v = 0 := by simp [BookGraph.w, he]
  have hr := G.compass_row p v
  rw [hw, hx] at hr
  have ho : G.T p = 2 * G.S p v + 1 := by
    simp only [BookGraph.cC, BookGraph.LC, BookGraph.hC, BookGraph.aC, BookGraph.bC,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, p] at hr ⊢
    linarith only [hr]
  obtain ⟨k, hk⟩ := ht
  omega

theorem r_book_gap3_unconditional_forces_square (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 7) m (m + 3)) :
    (∀ v, G.deg v = 2 * (m : ℤ) + 2) ∧ IsSquare (m + 2) := by
  have h := gap3_unconditional_forces_regular m hm G
  exact ⟨h, gap3_regular_forces_square m hm G fun i j => (h i).trans (h j).symm⟩

theorem r_book_gap3_unconditional_le (m : ℕ) (hm : 1 ≤ m) (hnsq : ¬ IsSquare (m + 2)) :
    BookGraph (4*m + 7) m (m + 3) → False :=
  fun G => hnsq (r_book_gap3_unconditional_forces_square m hm G).2

theorem r_book_8_11_le_39 : BookGraph 39 8 11 → False :=
  r_book_gap3_unconditional_le 8 (by decide) (by decide +kernel)

private theorem gap3_exception_count (n : ℕ) :
    #{m ∈ range n | ¬ (1 ≤ m ∧ ¬ IsSquare (m + 2))} ≤ n.sqrt + 2 := by
  let s := range (n.sqrt + 2)
  have h : (range n).filter (fun m => ¬ (1 ≤ m ∧ ¬ IsSquare (m + 2))) ⊆
      s.image (fun k => k*k - 2) := by
    intro m hm
    simp only [mem_filter, mem_range] at hm
    by_cases hz : m = 0
    · exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [hz]⟩
    obtain ⟨k, hk⟩ := not_not.mp (fun h => hm.2 ⟨by omega, h⟩ : ¬ ¬ IsSquare (m + 2))
    refine mem_image.mpr ⟨k, mem_range.mpr ?_, by omega⟩
    by_contra! hle
    have := Nat.mul_self_le_mul_self hle
    have hlt := Nat.lt_succ_sqrt n
    nlinarith [hm.1]
  exact (card_le_card h).trans (card_image_le.trans (card_range _).le)

theorem r_book_gap3_unconditional_density_one :
    Tendsto (fun n : ℕ =>
      (#{m ∈ range n | 1 ≤ m ∧ ¬ IsSquare (m + 2)} : ℝ) / n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 - 3 / √(n : ℝ)) atTop (𝓝 1) := by
    have h := (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 3
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : (n.sqrt : ℝ) ≤ √(n : ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq, Real.sq_sqrt hn'.le]
      exact_mod_cast Nat.sqrt_le n
    have h1 : 1 ≤ √(n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    have he := card_filter_add_card_filter_not (s := range n)
      (fun m => 1 ≤ m ∧ ¬ IsSquare (m + 2))
    rw [card_range] at he
    have hc := gap3_exception_count n
    rw [le_div_iff₀ hn', sub_mul, one_mul, div_mul_eq_mul_div,
      show 3*(n : ℝ) / √(n : ℝ) = 3*√(n : ℝ) by
        rw [div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt hn'.le]]
    linarith [show (n : ℝ) ≤ (#{m ∈ range n | 1 ≤ m ∧ ¬ IsSquare (m + 2)} : ℝ)
        + n.sqrt + 2 by exact_mod_cast (show n ≤ _ + n.sqrt + 2 from by omega)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_le_iff₀ (show 0 < (n : ℝ) by exact_mod_cast (show 0 < n by omega)), one_mul]
    exact_mod_cast (card_filter_le (range n) _).trans (card_range n).le

/-! Relabelling a finite vertex set preserves both common-neighbour counts. -/

private theorem book_of_finset {V : Type} [DecidableEq V] {N m n : ℕ}
    (s : Finset V) (hs : s.card = N) (R : V → V → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y ↔ R y x) (hdiag : ∀ x ∈ s, ¬ R x x)
    (counts : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      if R x y then #{z ∈ s | R x z ∧ R z y} + 1 = m
      else #{z ∈ s | z ≠ x ∧ z ≠ y ∧ ¬ R x z ∧ ¬ R z y} + 1 = n) :
    Nonempty (BookGraph N m n) := by
  let e := (equivFinOfCardEq hs).symm
  let f (i : Fin N) := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let A (i j) : ℤ := if R (f i) (f j) then 1 else 0
  have sum_card (P : V → Prop) [DecidablePred P] :
      (∑ k, if P (f k) then (1 : ℤ) else 0) = (s.filter P).card := by
    rw [← sum_boole, s.sum_subtype (p := fun z => z ∈ s) (fun _ => Iff.rfl)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hz (i j) : A i j = 0 ↔ ¬ R (f i) (f j) := by simp [A]
  refine ⟨⟨A, fun i j => by simp only [A, hsym (f i) (f j)],
    fun i => (hz i i).mpr (hdiag _ (e i).property),
    fun i j => by unfold A; split <;> simp, ?_, ?_⟩⟩
  · intro i j hij ha
    have hc := counts _ (e i).property _ (e j).property (hf.ne hij)
    have hr : R (f i) (f j) := by simpa [A] using ha
    rw [if_pos hr] at hc
    have hm := sum_card (fun z => R (f i) z ∧ R z (f j))
    simp only [A, ite_mul, one_mul, zero_mul, ite_and] at hm ⊢
    rw [hm, ← hc, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · intro i j hij ha
    have hc := counts _ (e i).property _ (e j).property (hf.ne hij)
    rw [if_neg ((hz i j).mp ha)] at hc
    have hn := sum_card (fun z => z ≠ f i ∧ z ≠ f j ∧ ¬ R (f i) z ∧ ¬ R z (f j))
    simp only [Ne, hf.eq_iff, hz] at hn ⊢
    rw [hn, ← hc, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-! The two subset graphs on a seven-element set. -/

private def subsets (r : ℕ) := powersetCard r (univ : Finset (Fin 7))

set_option maxHeartbeats 8000000 in
theorem r_book_4_6_exact : Nonempty (BookGraph 21 4 6) ∧ (BookGraph 22 4 6 → False) := by
  refine ⟨book_of_finset (subsets 2) (by decide +kernel)
    (fun x y => (x ∩ y).card = 0) ?_ ?_ ?_,
    r_book_general_gap_le_plus2 2 4 (by decide) (by decide)⟩
  · intro x y
    rw [inter_comm]
  · intro x hx
    simp [inter_self, (mem_powersetCard.mp hx).2]
  · decide +kernel

set_option maxHeartbeats 8000000 in
theorem r_book_7_10_exact : Nonempty (BookGraph 35 7 10) ∧ (BookGraph 36 7 10 → False) := by
  refine ⟨book_of_finset (subsets 3) (by decide +kernel)
    (fun x y => Even (x ∩ y).card) ?_ ?_ ?_,
    r_book_general_gap_le_plus2 3 7 (by decide) (by decide)⟩
  · intro x y
    rw [inter_comm]
  · intro x hx
    rw [inter_self, (mem_powersetCard.mp hx).2]
    decide
  · decide +kernel

namespace SymplecticBook

private abbrev Vec (a : ℕ) := Fin (2*a) → ZMod 2

variable {a : ℕ}

private def left (i : Fin a) : Fin (2*a) := ⟨2*i.val, by omega⟩
private def right (i : Fin a) : Fin (2*a) := ⟨2*i.val + 1, by omega⟩

private def form (x y : Vec a) : ZMod 2 :=
  ∑ i : Fin a, (x (left i) * y (right i) + x (right i) * y (left i))

private theorem symm (x y : Vec a) : form x y = form y x := by
  apply sum_congr rfl
  intro i _
  ring

private theorem alt (x : Vec a) : form x x = 0 := by
  apply sum_eq_zero
  intro i _
  rw [mul_comm, CharTwo.add_self_eq_zero]

private theorem additive (x y z : Vec a) : form (x+y) z = form x z + form y z := by
  unfold form
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

private theorem nondegenerate {x : Vec a} (hx : x ≠ 0) : ∃ y, form x y ≠ 0 := by
  by_contra! h
  apply hx
  have lr (i j : Fin a) : left i ≠ right j := by simp [left, right]; omega
  have rl (i j : Fin a) : right i ≠ left j := (lr j i).symm
  have ll (i j : Fin a) : left i = left j ↔ i = j := by simp [left, Fin.ext_iff]
  have rr (i j : Fin a) : right i = right j ↔ i = j := by simp [right, Fin.ext_iff]
  funext k
  let i : Fin a := ⟨k.val / 2, by omega⟩
  have hk : k = left i ∨ k = right i := by
    simp only [Fin.ext_iff, left, right, i]
    omega
  rcases hk with hk | hk
  · rw [hk]
    simpa [form, Pi.single_apply, lr, rr, mul_ite] using h (Pi.single (right i) 1)
  · rw [hk]
    simpa [form, Pi.single_apply, rl, ll, mul_ite] using h (Pi.single (left i) 1)

/-- The nontrivial additive character of the binary field. -/
private def χ (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem character_add : ∀ b c : ZMod 2, χ (b+c) = χ b * χ c := by decide +kernel

private theorem orthogonal {x : Vec a} (hx : x ≠ 0) : ∑ z, χ (form x z) = 0 := by
  obtain ⟨y, hy⟩ := nondegenerate hx
  have h (z : Vec a) : χ (form x (z+y)) = -χ (form x z) := by
    rw [symm, additive, symm z, symm y, character_add, show χ (form x y) = -1 from if_neg hy]
    ring
  have he := Equiv.sum_comp (Equiv.addRight y) (fun z => χ (form x z))
  simp only [Equiv.coe_addRight, h, sum_neg_distrib] at he
  omega

private theorem card_vec (a : ℕ) : Fintype.card (Vec a) = 4^a := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  rfl

private theorem pow_four (ha : 2 ≤ a) : 4^a = 4 * 4^(a-1) := by
  conv => lhs; rw [show a = a - 1 + 1 by omega, pow_succ, mul_comm]

private theorem quarter_ge (ha : 2 ≤ a) : 4 ≤ 4^(a-1) := by
  simpa using (Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ a-1 by omega))

/-- The two independent binary forms have four equally sized joint fibres. -/
private theorem joint_fiber (ha : 2 ≤ a) {x y : Vec a} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) (b c : ZMod 2) :
    #{z | form x z = b ∧ form y z = c} = 4^(a-1) := by
  have hn : x + y ≠ 0 := by
    intro h
    have hyy : y + y = 0 := by funext i; exact CharTwo.add_self_eq_zero (y i)
    exact hxy (add_right_cancel (h.trans hyy.symm))
  have hind : ∀ t u p q : ZMod 2,
      4 * (if t = p ∧ u = q then (1 : ℤ) else 0) =
        1 + χ p * χ t + χ q * χ u + χ (p+q) * χ (t+u) := by decide +kernel
  have h (z : Vec a) : 4 * (if form x z = b ∧ form y z = c then (1 : ℤ) else 0) =
      1 + χ b * χ (form x z) + χ c * χ (form y z) + χ (b+c) * χ (form (x+y) z) := by
    rw [additive, hind]
  have hs := sum_congr (s₁ := univ) rfl (fun z _ => h z)
  simp only [← mul_sum, sum_boole, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, orthogonal hx, orthogonal hy, orthogonal hn, mul_zero, add_zero, card_vec,
    pow_four ha] at hs
  omega

private def vertices (a : ℕ) := (univ : Finset (Vec a)).erase 0

private theorem order (a : ℕ) : (vertices a).card = 4^a - 1 := by
  rw [vertices, card_erase_of_mem (mem_univ _), card_univ, card_vec]

private abbrev red (x y : Vec a) := x ≠ y ∧ form x y = 0

private theorem red_symm (x y : Vec a) : red x y ↔ red y x := by
  rw [red, red, symm, ne_comm]

private theorem zero_right (x : Vec a) : form x 0 = 0 := by simp [form]

private theorem degree (ha : 2 ≤ a) {x : Vec a} (hx : x ≠ 0) :
    #{z ∈ vertices a | red x z} = 2 * 4^(a-1) - 2 := by
  let K : Finset (Vec a) := {z | form x z = 0}
  have hi (z : Vec a) : 2 * (if form x z = 0 then (1 : ℤ) else 0) = 1 + χ (form x z) := by
    unfold χ
    split <;> decide
  have hs := sum_congr (s₁ := univ) rfl (fun z _ => hi z)
  simp only [← mul_sum, sum_boole, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, orthogonal hx, add_zero, card_vec, pow_four ha] at hs
  have hk : K.card = 2 * 4^(a-1) := by unfold K; omega
  have he : {z ∈ vertices a | red x z} = (K.erase 0).erase x := by
    ext z
    simp [vertices, red, K, ne_comm (a := x), and_left_comm]
  rw [he, card_erase_of_mem (by simp [K, hx, alt]),
    card_erase_of_mem (by simp [K, zero_right]), hk]
  omega

private theorem common_red (ha : 2 ≤ a) {x y : Vec a}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    #{z ∈ vertices a | red x z ∧ red z y} =
      if red x y then 4^(a-1) - 3 else 4^(a-1) - 1 := by
  let K : Finset (Vec a) := {z | form x z = 0 ∧ form y z = 0}
  have hk : K.card = 4^(a-1) := joint_fiber ha hx hy hxy 0 0
  have he : {z ∈ vertices a | red x z ∧ red z y} = ((K.erase 0).erase x).erase y := by
    ext z
    simp only [vertices, red, K, mem_erase, mem_filter, mem_univ, true_and,
      symm z y, ne_comm (a := x) (b := z), and_comm, and_left_comm, and_assoc]
  have h0 : (0 : Vec a) ∈ K := by simp [K, zero_right]
  rw [he]
  split
  next h =>
    rw [card_erase_of_mem (by simp [K, hy, hxy.symm, h.2, alt]),
      card_erase_of_mem (by simp [K, hx, symm y x, h.2, alt]), card_erase_of_mem h0, hk]
    omega
  next h =>
    have hn : form x y ≠ 0 := fun h' => h ⟨hxy, h'⟩
    rw [erase_eq_of_notMem (by simp [K, hn]),
      erase_eq_of_notMem (by simp [K, symm y x, hn]), card_erase_of_mem h0, hk]

private theorem common_blue (ha : 2 ≤ a) {x y : Vec a}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hn : ¬ red x y) :
    #{z ∈ vertices a | z ≠ x ∧ z ≠ y ∧ ¬ red x z ∧ ¬ red z y} = 4^(a-1) := by
  let X := (vertices a).filter (red x)
  let Y := (vertices a).filter (red y)
  have hc := card_union_add_card_inter X Y
  have hi : X ∩ Y = {z ∈ vertices a | red x z ∧ red z y} := by
    ext z
    simp only [X, Y, mem_inter, mem_filter, red_symm z y]
    tauto
  have hX : X.card = 2 * 4^(a-1) - 2 := degree ha hx
  have hY : Y.card = 2 * 4^(a-1) - 2 := degree ha hy
  rw [hi, common_red ha hx hy hxy, if_neg hn, hX, hY] at hc
  have hu : X ∪ Y ⊆ vertices a := union_subset (filter_subset _ _) (filter_subset _ _)
  have he : {z ∈ vertices a | z ≠ x ∧ z ≠ y ∧ ¬ red x z ∧ ¬ red z y} =
      (((vertices a) \ (X ∪ Y)).erase x).erase y := by
    ext z
    by_cases hz : z ∈ vertices a <;>
      simp [X, Y, hz, symm z y, eq_comm (a := z) (b := y), and_left_comm, and_comm]
  have hxm : x ∈ vertices a \ (X ∪ Y) := by
    simp [X, Y, vertices, hx, (red_symm y x).not.mpr hn, show ¬ red x x by simp [red]]
  have hym : y ∈ (vertices a \ (X ∪ Y)).erase x := by
    simp [X, Y, vertices, hy, hxy.symm, hn, show ¬ red y y by simp [red]]
  rw [he, card_erase_of_mem hym, card_erase_of_mem hxm, card_sdiff_of_subset hu,
    order, pow_four ha]
  have := quarter_ge ha
  omega

theorem _root_.symplectic_book_witness (a : ℕ) (ha : 2 ≤ a) :
    Nonempty (BookGraph (4^a - 1) (4^(a - 1) - 2) (4^(a - 1) + 1)) := by
  refine book_of_finset (vertices a) (order a) red red_symm (by simp [red]) ?_
  intro x hx y hy hxy
  simp only [vertices, mem_erase, mem_univ, and_true] at hx hy
  split
  next h =>
    rw [common_red ha hx hy hxy, if_pos h]
    have := quarter_ge ha
    omega
  next h => rw [common_blue ha hx hy hxy h]

theorem _root_.r_book_gap3_pow4_exact (a : ℕ) (ha : 2 ≤ a) :
    Nonempty (BookGraph (4^a - 1) (4^(a - 1) - 2) (4^(a - 1) + 1)) ∧
    (BookGraph (4^a) (4^(a - 1) - 2) (4^(a - 1) + 1) → False) := by
  refine ⟨symplectic_book_witness a ha, ?_⟩
  have := quarter_ge ha
  have h := r_book_general_gap_le_plus2 3 (4^(a-1) - 2) (by omega) (by omega)
  rw [show 4 * (4^(a-1) - 2) + 2 * 3 + 2 = 4^a by rw [pow_four ha]; omega,
      show 4^(a-1) - 2 + 3 = 4^(a-1) + 1 by omega] at h
  exact h

end SymplecticBook
