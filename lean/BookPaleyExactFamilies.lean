import BookSRGAndVarianceBounds
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open UniversalCompass Finset

/-! The Paley and double Paley constructions for the exact book Ramsey families
of Rousseau and Sheehan (1978). The two residue classes exclude zero. -/

noncomputable section

namespace BookPaley

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

def QR : Finset F := {x | x ≠ 0 ∧ IsSquare x}

def NQR : Finset F := {x | x ≠ 0 ∧ ¬ IsSquare x}

variable {F}

/-- Cardinality of the intersection of S with the translate a + T. -/
def overlap (S T : Finset F) (a : F) : ℕ := #{z ∈ S | z - a ∈ T}

structure PaleyCounts (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) : Prop where
  positive : 1 ≤ k
  neg_one : IsSquare (-1 : F)
  qr_symm : ∀ x y : F, x - y ∈ QR F ↔ y - x ∈ QR F
  nqr_symm : ∀ x y : F, x - y ∈ NQR F ↔ y - x ∈ NQR F
  qr_card : #(QR F) = 2*k
  nqr_card : #(NQR F) = 2*k
  square : ∀ a ∈ QR F,
    overlap (QR F) (QR F) a = k - 1 ∧ overlap (QR F) (NQR F) a = k ∧
    overlap (NQR F) (QR F) a = k ∧ overlap (NQR F) (NQR F) a = k
  nonsquare : ∀ a ∈ NQR F,
    overlap (QR F) (QR F) a = k ∧ overlap (QR F) (NQR F) a = k ∧
    overlap (NQR F) (QR F) a = k ∧ overlap (NQR F) (NQR F) a = k - 1

private def hit (S : Finset F) (x : F) : ℤ := if x ∈ S then 1 else 0

omit [Field F] in
private theorem hit_sum (S : Finset F) : ∑ x, hit S x = (#S : ℤ) := by
  simp [hit]

private theorem hit_mul (S T : Finset F) (a : F) :
    ∑ z, hit S z * hit T (z - a) = (overlap S T a : ℤ) := by
  simp only [hit, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, sum_boole, overlap]

private theorem hit_add (x : F) :
    hit (QR F) x + hit (NQR F) x = 1 - if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [hit, QR, NQR, hx]
  by_cases hs : IsSquare x <;> simp [hit, QR, NQR, hx, hs]

private theorem char_diff (x : F) :
    quadraticChar F x = hit (QR F) x - hit (NQR F) x := by
  by_cases hx : x = 0
  · simp [hit, QR, NQR, hx]
  by_cases hs : IsSquare x
  · simp [hit, QR, NQR, hx, hs, (quadraticChar_one_iff_isSquare hx).mpr hs]
  · simp [hit, QR, NQR, hx, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]

private theorem row_total (S : Finset F) (a : F) :
    (overlap S (QR F) a : ℤ) + overlap S (NQR F) a = #S - hit S a := by
  rw [← hit_mul, ← hit_mul, ← sum_add_distrib]
  simp only [← mul_add, hit_add, sub_eq_zero, mul_sub, mul_one, mul_ite, mul_zero,
    sum_sub_distrib, hit_sum, Fintype.sum_ite_eq']

/-- Scaling by a turns the character correlation into the quadratic Jacobi sum. -/
private theorem correlation (hc : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1)
    {a : F} (ha : a ≠ 0) :
    ∑ z, quadraticChar F z * quadraticChar F (z - a) = -1 := by
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hc)
  rw [(quadraticChar_isQuadratic F).inv, hm, jacobiSum] at hj
  rw [← hj, ← Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun z => quadraticChar F z *
    quadraticChar F (z - a))]
  refine sum_congr rfl fun t _ => ?_
  change quadraticChar F (a * t) * quadraticChar F (a * t - a) = _
  rw [show a * t - a = a * (-1) * (1 - t) by ring, map_mul, map_mul, map_mul, hm,
    mul_one, mul_mul_mul_comm, ← sq, quadraticChar_sq_one ha, one_mul]

theorem _root_.paley_counts (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hq : Fintype.card F = 4*k + 1) : PaleyCounts F k := by
  have hc : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_of_char_two h
    omega
  have hn : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  have hm := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hn
  have hs (x y : F) : IsSquare (x - y) ↔ IsSquare (y - x) :=
    ⟨fun h => by simpa using hn.mul h, fun h => by simpa using hn.mul h⟩
  have hr (x y : F) : x - y ∈ QR F ↔ y - x ∈ QR F := by
    simp only [QR, mem_filter_univ, sub_ne_zero, hs x y, ne_comm (a := x) (b := y)]
  have ht (x y : F) : x - y ∈ NQR F ↔ y - x ∈ NQR F := by
    simp only [NQR, mem_filter_univ, sub_ne_zero, hs x y, ne_comm (a := x) (b := y)]
  have hsum := sum_congr (s₁ := univ) rfl (fun x _ => hit_add (F := F) x)
  simp only [sum_add_distrib, hit_sum, sum_sub_distrib, Fintype.sum_ite_eq',
    sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  have hdiff := quadraticChar_sum_zero hc
  simp only [char_diff, sum_sub_distrib, hit_sum] at hdiff
  have hR : #(QR F) = 2*k := by omega
  have hT : #(NQR F) = 2*k := by omega
  -- Reflection interchanges the mixed entries. The row totals and the
  -- character correlation then determine all four entries.
  have table (a : F) (ha : a ≠ 0) :
      (overlap (QR F) (QR F) a : ℤ) = k - hit (QR F) a ∧
      overlap (QR F) (NQR F) a = k ∧ overlap (NQR F) (QR F) a = k ∧
      (overlap (NQR F) (NQR F) a : ℤ) = k - hit (NQR F) a := by
    have hmix : (overlap (QR F) (NQR F) a : ℤ) = overlap (NQR F) (QR F) a := by
      rw [← hit_mul, ← hit_mul, ← (Equiv.subLeft a).sum_comp
        (fun z => hit (QR F) z * hit (NQR F) (z - a))]
      refine sum_congr rfl fun z _ => ?_
      simp only [Equiv.subLeft_apply, hit, hr a z, sub_right_comm a z a, sub_self,
        ht 0 z, sub_zero, mul_comm]
    have hcorr := correlation hc hm ha
    simp only [char_diff, sub_mul, mul_sub, sum_sub_distrib, hit_mul] at hcorr
    have hab := hit_add a
    rw [if_neg ha] at hab
    have := row_total (QR F) a
    have := row_total (NQR F) a
    omega
  have := Fintype.one_lt_card (α := F)
  refine ⟨by omega, hn, hr, ht, hR, hT, ?_, ?_⟩
  all_goals
    intro a ha
    have hz : a ≠ 0 := (mem_filter.mp ha).2.1
    have h := table a hz
    have hab := hit_add a
    simp only [hit, ha, hz, if_true, if_false] at h hab
    omega

/-- On a blue pair of a d-regular graph, the blue common count is the red
common count plus N - 2d - 2, by deleting the two endpoints. -/
private def ofRegular {V : Type*} [Fintype V] {N m n : ℕ} (size : Fintype.card V = N)
    (A : V → V → ℤ) (d : ℤ) (sym : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = 0)
    (bin : ∀ i j, A i j = 0 ∨ A i j = 1) (reg : ∀ i, ∑ j, A i j = d)
    (pairs : ∀ i j, i ≠ j →
      let c := ∑ z, A i z * A j z
      (A i j = 1 → c ≤ (m : ℤ) - 1) ∧ (A i j = 0 → c + N - 2*d - 2 ≤ (n : ℤ) - 1)) :
    BookGraph N m n := by
  let e := (Fintype.equivFinOfCardEq size).symm
  have common (i j : Fin N) : ∑ k, A (e i) (e k) * A (e k) (e j) =
      ∑ z, A (e i) z * A (e j) z := by
    simp_rw [show ∀ k, A (e k) (e j) = A (e j) (e k) from fun k => sym _ _]
    exact e.sum_comp (fun z => A (e i) z * A (e j) z)
  refine ⟨fun i j => A (e i) (e j), fun _ _ => sym _ _, fun _ => diag _, fun _ _ => bin _ _,
    ?_, ?_⟩
  · intro i j hij h
    rw [common]
    exact (pairs _ _ (e.injective.ne hij)).1 h
  · intro i j hij h
    have row : ∑ k, A (e i) (e k) = d := (e.sum_comp (A (e i))).trans (reg _)
    have col : ∑ k, A (e k) (e j) = d := by
      simp_rw [show ∀ k, A (e k) (e j) = A (e j) (e k) from fun k => sym _ _]
      exact (e.sum_comp (A (e j))).trans (reg _)
    have hb := (pairs _ _ (e.injective.ne hij)).2 h
    refine le_trans (le_of_eq ?_) hb
    refine Eq.trans (b := ∑ k, (A (e i) (e k) * A (e k) (e j) + 1 - A (e i) (e k) -
      A (e k) (e j) - (if k = i then 1 else 0) - (if k = j then 1 else 0))) ?_ ?_
    · refine sum_congr rfl fun k _ => ?_
      by_cases hi : k = i
      · subst k
        simp [diag, h, hij]
      by_cases hj : k = j
      · subst k
        simp [diag, h, hi]
      rcases bin (e i) (e k) with h₁ | h₁ <;> rcases bin (e k) (e j) with h₂ | h₂ <;>
        simp [hi, hj, h₁, h₂]
    · simp only [sum_sub_distrib, sum_add_distrib, common, row, col, Fintype.sum_ite_eq',
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

variable {k : ℕ}

private theorem translate (S : Finset F) (x : F) : ∑ z, hit S (z - x) = (#S : ℤ) :=
  ((Equiv.subRight x).sum_comp (hit S)).trans (hit_sum S)

private theorem translate_pair (S T : Finset F) (x y : F) :
    ∑ z, hit S (z - x) * hit T (z - y) = (overlap S T (y - x) : ℤ) := by
  rw [← hit_mul, ← (Equiv.subRight x).sum_comp (fun z => hit S z * hit T (z - (y - x)))]
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]

/-- The Paley graph on the additive group of F. -/
def paley (hq : Fintype.card F = 4*k + 1) : BookGraph (4*k + 1) k k := by
  have H := paley_counts F hq
  have hk := H.positive
  refine ofRegular hq (fun x y => hit (QR F) (y - x)) (2*k) ?_ ?_ ?_ ?_ ?_
  · intro x y
    simp only [hit, H.qr_symm x y]
  · intro x
    simp [hit, QR]
  · intro x y
    unfold hit
    split <;> simp
  · intro x
    simp only [translate, H.qr_card, Nat.cast_mul, Nat.cast_ofNat]
  · intro x y hxy
    dsimp only
    rw [translate_pair]
    by_cases h : y - x ∈ QR F
    · rw [(H.square _ h).1, hit, if_pos h]
      omega
    · have ht : y - x ∈ NQR F := by
        have hn := sub_ne_zero.mpr hxy.symm
        simpa [NQR, QR, hn] using h
      rw [(H.nonsquare _ ht).1, hit, if_neg h]
      omega

/-- Only the second diagonal block uses nonsquares. -/
private def block (F : Type*) [Field F] [Fintype F] [DecidableEq F] (i j : Fin 2) :
    Finset F := if i = 1 ∧ j = 1 then NQR F else QR F

private def doubleAdj (u v : Fin 2 × F) : ℤ := hit (block F u.1 v.1) (v.2 - u.2)

/-- The degree is 4k on 8k + 2 vertices, so a blue pair has as many common
blue neighbors as common red neighbors. For a blue pair in layer 1 the two
layers contribute k and k - 1, respectively. -/
private theorem double_common (H : PaleyCounts F k) (i j : Fin 2) (x y : F)
    (hne : (i, x) ≠ (j, y)) :
    ∑ z, doubleAdj (i, x) z * doubleAdj (j, y) z =
      if i = j then
        if i = 0 then 2 * ((k : ℤ) - hit (QR F) (y - x)) else 2*k - 1
      else 2*k - hit (QR F) (y - x) := by
  have hk := H.positive
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [doubleAdj, translate_pair]
  by_cases h : y = x
  · subst y
    have hij : i ≠ j := fun e => hne (by rw [e])
    have rr : overlap (QR F) (QR F) 0 = 2*k := by simp [overlap, H.qr_card]
    have rt : overlap (QR F) (NQR F) 0 = 0 := by
      simp +contextual [overlap, filter_eq_empty_iff, QR, NQR]
    have tr : overlap (NQR F) (QR F) 0 = 0 := by
      simp +contextual [overlap, filter_eq_empty_iff, QR, NQR]
    have hz : hit (QR F) 0 = 0 := by simp [hit, QR]
    fin_cases i <;> fin_cases j <;> simp [block, rr, rt, tr, hz] at hij ⊢
  have hn := sub_ne_zero.mpr h
  by_cases hr : y - x ∈ QR F
  · obtain ⟨rr, rt, tr, tt⟩ := H.square _ hr
    fin_cases i <;> fin_cases j <;> simp [block, rr, rt, tr, tt, hit, hr] <;> omega
  · have ht : y - x ∈ NQR F := by simpa [NQR, QR, hn] using hr
    obtain ⟨rr, rt, tr, tt⟩ := H.nonsquare _ ht
    fin_cases i <;> fin_cases j <;> simp [block, rr, rt, tr, tt, hit, hr] <;> omega

/-- Two Paley layers with complementary internal edges and square cross differences. -/
def doublePaley (hq : Fintype.card F = 4*k + 1) :
    BookGraph (2 * (4*k + 1)) (2*k) (2*k + 1) := by
  have H := paley_counts F hq
  refine ofRegular (V := Fin 2 × F) (by simp [Fintype.card_prod, hq])
    doubleAdj (4*k) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, x⟩ ⟨j, y⟩
    simp only [doubleAdj, block, and_comm (a := j = 1) (b := i = 1)]
    split <;> simp only [hit, H.qr_symm x y, H.nqr_symm x y]
  · rintro ⟨i, x⟩
    fin_cases i <;> simp [doubleAdj, block, hit, QR, NQR]
  · intro u v
    unfold doubleAdj hit
    split <;> simp
  · rintro ⟨i, x⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [doubleAdj, translate]
    fin_cases i <;> simp [block, H.qr_card, H.nqr_card] <;> omega
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    dsimp only
    rw [double_common H i j x y h]
    fin_cases i <;> fin_cases j <;> simp [doubleAdj, block] <;> omega

end BookPaley

open BookPaley

private theorem paley_field {q : ℕ} (hpp : IsPrimePow q) (hmod : q % 4 = 1) :
    ∃ (k : ℕ) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 4*k + 1 ∧ q = 4*k + 1 ∧ 1 ≤ k := by
  have := hpp.two_le
  obtain ⟨p, r, hp, hr, he⟩ := (isPrimePow_nat_iff q).mp hpp
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p r)
  refine ⟨q / 4, GaloisField p r, inferInstance, inferInstance, ?_, by omega, by omega⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr.ne', he]
  omega

/-- For q = 4k + 1 a prime power, R(Bₖ, Bₖ) = 4k + 2. -/
theorem r_book_diagonal_paley_exact (q : ℕ) (hpp : IsPrimePow q) (hmod : q % 4 = 1) :
    Nonempty (BookGraph q ((q - 1) / 4) ((q - 1) / 4)) ∧
    (BookGraph (q + 1) ((q - 1) / 4) ((q - 1) / 4) → False) := by
  classical
  obtain ⟨k, F, _, _, hF, rfl, hk⟩ := paley_field hpp hmod
  rw [show (4*k + 1 - 1) / 4 = k by omega]
  exact ⟨⟨paley hF⟩, r_book_diagonal_le k hk⟩

/-- For q = 2m + 1 a prime power congruent to 1 modulo 4, R(Bₘ, Bₘ₊₁) = 4m + 3. -/
theorem r_book_gap1_paley_exact (q : ℕ) (hpp : IsPrimePow q) (hmod : q % 4 = 1) :
    Nonempty (BookGraph (2 * q) ((q - 1) / 2) ((q + 1) / 2)) ∧
    (BookGraph (2 * q + 1) ((q - 1) / 2) ((q + 1) / 2) → False) := by
  classical
  obtain ⟨k, F, _, _, hF, rfl, hk⟩ := paley_field hpp hmod
  rw [show (4*k + 1 - 1) / 2 = 2*k by omega, show (4*k + 1 + 1) / 2 = 2*k + 1 by omega,
    show 2 * (4*k + 1) + 1 = 4 * (2*k) + 3 by omega]
  exact ⟨⟨doublePaley hF⟩, r_book_gap1_le (2*k) (by omega)⟩

theorem r_book_gap2_paley_window (q : ℕ) (hpp : IsPrimePow q) (hmod : q % 4 = 1)
    (hne : q ≠ 9) :
    Nonempty (BookGraph (2 * q) ((q - 1) / 2) ((q + 3) / 2)) ∧
    (BookGraph (2 * q + 3) ((q - 1) / 2) ((q + 3) / 2) → False) := by
  constructor
  · obtain ⟨G⟩ := (r_book_gap1_paley_exact q hpp hmod).1
    exact ⟨{ G with blue_book := fun i j h e => (G.blue_book i j h e).trans (by omega) }⟩
  · have := hpp.two_le
    rw [show 2*q + 3 = 4 * ((q - 1) / 2) + 5 by omega,
      show (q + 3) / 2 = (q - 1) / 2 + 2 by omega]
    exact r_book_gap2_le _ (by omega) (by omega)

/-- The red graph is the complete bipartite graph with two parts of size n + 1. -/
theorem r_book_b1_bipartite_ge (n : ℕ) (_hn : 1 ≤ n) :
    Nonempty (BookGraph (2 * n + 2) 1 n) := by
  refine ⟨ofRegular (V := Fin 2 × Fin (n+1)) (by simp [Fintype.card_prod, mul_add])
    (fun u v => if u.1 = v.1 then 0 else 1) (n+1) ?_ ?_ ?_ ?_ ?_⟩
  · intro u v
    simp only [eq_comm (a := u.1) (b := v.1)]
  · intro u
    simp
  · intro u v
    split <;> simp
  · rintro ⟨i, x⟩
    fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  · rintro ⟨i, x⟩ ⟨j, y⟩ _
    fin_cases i <;> fin_cases j <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> omega

theorem r_book_2_3_exact :
    Nonempty (BookGraph 10 2 3) ∧ (BookGraph 11 2 3 → False) :=
  r_book_gap1_paley_exact 5 (Nat.Prime.isPrimePow (by norm_num)) rfl

theorem r_book_4_5_exact :
    Nonempty (BookGraph 18 4 5) ∧ (BookGraph 19 4 5 → False) :=
  r_book_gap1_paley_exact 9
    ((isPrimePow_nat_iff 9).mpr ⟨3, 2, by norm_num, by decide, rfl⟩) rfl

theorem r_book_6_7_exact :
    Nonempty (BookGraph 26 6 7) ∧ (BookGraph 27 6 7 → False) :=
  r_book_gap1_paley_exact 13 (Nat.Prime.isPrimePow (by norm_num)) rfl

theorem r_book_8_9_exact :
    Nonempty (BookGraph 34 8 9) ∧ (BookGraph 35 8 9 → False) :=
  r_book_gap1_paley_exact 17 (Nat.Prime.isPrimePow (by norm_num)) rfl

theorem r_book_12_13_exact :
    Nonempty (BookGraph 50 12 13) ∧ (BookGraph 51 12 13 → False) :=
  r_book_gap1_paley_exact 25
    ((isPrimePow_nat_iff 25).mpr ⟨5, 2, by norm_num, by decide, rfl⟩) rfl

theorem r_book_3_3_exact :
    Nonempty (BookGraph 13 3 3) ∧ (BookGraph 14 3 3 → False) :=
  r_book_diagonal_paley_exact 13 (Nat.Prime.isPrimePow (by norm_num)) rfl
