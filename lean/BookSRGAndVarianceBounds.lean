import AllGapBookRegular
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Trace

open UniversalCompass Finset Matrix

set_option maxHeartbeats 1200000

/-! The sum of the ordered pair deficits is the remainder in the variance bound. -/

private theorem goodman_identity (N m n : ℕ) (G : BookGraph N m n) :
    3 * (N : ℤ) * (N - 1) * (N - 2 * ((m : ℤ) + n) - 1) +
      (∑ v, (6 * G.deg v - 3 * ((N : ℤ) - 1) + ((n : ℤ) - m)) ^ 2) +
      12 * G.W = (N : ℤ) * ((n : ℤ) - m) ^ 2 := by
  let b := 3 * ((N : ℤ) - 1) - (n - (m : ℤ))
  have hs (v) : (6 * G.deg v - 3 * ((N : ℤ) - 1) + ((n : ℤ) - m)) ^ 2 =
      36 * G.deg v ^ 2 - 12 * b * G.deg v + b ^ 2 := by unfold b; ring
  simp only [hs, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, G.compass_global 0,
    BookGraph.cC, BookGraph.LC, BookGraph.hC, BookGraph.aC, BookGraph.bC,
    BookGraph.T, BookGraph.Q, BookGraph.x, sub_zero, b]
  ring

theorem book_goodman_variance_bound (N m n : ℕ) (G : BookGraph N m n) :
    3 * (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2 * ((m : ℤ) + n) - 1) +
      ∑ v : Fin N, (6 * G.deg v - 3 * ((N : ℤ) - 1) + ((n : ℤ) - m)) ^ 2 ≤
    (N : ℤ) * ((n : ℤ) - m) ^ 2 := by
  rw [← goodman_identity N m n G]
  exact le_add_of_nonneg_right (mul_nonneg (by decide)
    (sum_nonneg fun i _ => G.w_nonneg i))

theorem r_book_general_gap_le_plus2 (d m : ℕ) (hm : 1 ≤ m)
    (h : d ^ 2 < 3 * (4 * m + 2 * d + 1)) :
    BookGraph (4 * m + 2 * d + 2) m (m + d) → False := by
  intro G
  have hb := book_goodman_variance_bound _ _ _ G
  have he := (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hb
  push_cast at he
  have hd : (d : ℤ) ^ 2 < 3 * (4 * m + 2 * (d : ℤ) + 1) := by exact_mod_cast h
  linarith only [he, mul_lt_mul_of_pos_left hd
    (show (0 : ℤ) < 4 * m + 2 * (d : ℤ) + 2 by positivity)]

theorem r_book_diagonal_le (m : ℕ) (hm : 1 ≤ m) (G : BookGraph (4*m + 2) m m) :
    False := r_book_general_gap_le_plus2 0 m hm (by simp) G

private theorem small_gap_degree {d m : ℕ} (hd : d ≤ 2)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (i) :
    G.deg i = 2 * (m : ℤ) + d := by
  let F (v) := 6 * G.deg v - 3 * (4 * (m : ℤ) + 2 * d) + d
  have hb := book_goodman_variance_bound _ _ _ G
  push_cast at hb
  rw [show 4*(m : ℤ) + 2*d + 1 - 2*(m + (m + (d : ℤ))) - 1 = 0 by ring,
    mul_zero, zero_add, add_sub_cancel_right, add_sub_cancel_left] at hb
  have hs : (∑ v, F v ^ 2) ≤ ∑ _v : Fin (4*m + 2*d + 1), (d : ℤ) ^ 2 := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hb
  have hl (v) (_ : v ∈ univ) : (d : ℤ) ^ 2 ≤ F v ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (Int.natCast_nonneg d), le_abs]
    unfold F
    omega
  have hi := (sum_eq_sum_iff_of_le hl).mp (le_antisymm (sum_le_sum hl) hs) i (mem_univ i)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h <;> unfold F at h <;> omega

theorem r_book_gap1_le (m : ℕ) (hm : 1 ≤ m) (G : BookGraph (4*m + 3) m (m+1)) :
    False :=
  gap1_regular_impossible m hm G fun i j =>
    (small_gap_degree (d := 1) (by decide) G i).trans
      (small_gap_degree (d := 1) (by decide) G j).symm

theorem r_book_gap2_le (m : ℕ) (hm : 1 ≤ m) (hne : m ≠ 4)
    (G : BookGraph (4*m + 5) m (m+2)) : False :=
  hne (gap2_regular_forces_m4 m hm G fun i j =>
    (small_gap_degree (d := 2) le_rfl G i).trans (small_gap_degree (d := 2) le_rfl G j).symm)

/-- The adjacency matrix of a nontrivial strongly regular graph. -/
structure SRG (N k lam mu : ℕ) where
  A : Matrix (Fin N) (Fin N) ℝ
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  zero_one : ∀ i j, A i j = 0 ∨ A i j = 1
  regular : ∀ i, ∑ j, A i j = (k : ℝ)
  common : ∀ i j, i ≠ j → (A * A) i j = if A i j = 1 then (lam : ℝ) else mu
  noncomplete : k + 1 < N
  mu_pos : 0 < mu
  mu_lt : mu < k

namespace SRG

variable {N k lam mu : ℕ} (G : SRG N k lam mu) {x y : ℝ}

noncomputable def mult (x : ℝ) : ℕ :=
  Module.finrank ℝ (Module.End.eigenspace G.A.toLin' x)

/-- The roots of the adjacency relation on the complement of the constants. -/
structure Roots (k lam mu : ℕ) (x y : ℝ) : Prop where
  sum : x + y = (lam : ℝ) - mu
  prod : x * y = (mu : ℝ) - k

theorem Roots.swap (h : Roots k lam mu x y) : Roots k lam mu y x :=
  ⟨(add_comm _ _).trans h.sum, (mul_comm _ _).trans h.prod⟩

include G in
theorem roots_exist : ∃ r s : ℝ, 0 < r ∧ s < 0 ∧ Roots k lam mu r s := by
  let b := (lam : ℝ) - mu
  let t := Real.sqrt (b^2 + 4*((k : ℝ) - mu))
  have hk : (mu : ℝ) < k := by exact_mod_cast G.mu_lt
  have ht : t^2 = b^2 + 4*((k : ℝ) - mu) := Real.sq_sqrt (by nlinarith)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  refine ⟨(b+t)/2, (b-t)/2, ?_, ?_, ⟨by unfold b; ring, ?_⟩⟩ <;> nlinarith

private def J (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := of fun _ _ => 1

private theorem AJ : G.A * J N = (k : ℝ) • J N := by
  ext i j
  simp [Matrix.mul_apply, J, G.regular]

private theorem JA : J N * G.A = (k : ℝ) • J N := by
  ext i j
  simp [Matrix.mul_apply, J, fun l => G.symm l j, G.regular]

private theorem JJ (N : ℕ) : J N * J N = (N : ℝ) • J N := by
  ext i j
  simp [Matrix.mul_apply, J]

private theorem square :
    G.A * G.A = ((k : ℝ) - mu) • (1 : Matrix (Fin N) (Fin N) ℝ) +
      ((lam : ℝ) - mu) • G.A + (mu : ℝ) • J N := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hs : (G.A * G.A) i i = (k : ℝ) := by
      rw [Matrix.mul_apply, ← G.regular i]
      refine sum_congr rfl fun j _ => ?_
      rw [G.symm j i]
      rcases G.zero_one i j with h | h <;> simp [h]
    simp [hs, G.loopless, J]
  · rw [G.common i j hij]
    rcases G.zero_one i j with h | h <;> simp [h, J, hij]

include G in
theorem parameters :
    (k : ℝ) * (k - (lam : ℝ) - 1) = ((N : ℝ) - k - 1) * mu := by
  let i : Fin N := ⟨0, by have := G.noncomplete; omega⟩
  have h := mul_assoc G.A G.A (J N)
  rw [G.square, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, G.AJ, JJ, Matrix.mul_smul, G.AJ] at h
  have he := congrArg (fun M => M i i) h
  simp [J] at he
  linarith

private noncomputable def c (N k : ℕ) (y : ℝ) := ((k : ℝ) - y) / N

/-- The projection onto the first root space, multiplied by the root difference. -/
private noncomputable def B (y : ℝ) :=
  G.A - y • (1 : Matrix (Fin N) (Fin N) ℝ) - c N k y • J N

private structure Facts (N k mu : ℕ) (x y : ℝ) : Prop where
  lt : x < k
  ne : x ≠ y
  sep : y * (y+1) ≠ 0
  shift : (N : ℝ) * c N k y = k - y
  coeff : ((k : ℝ) - x) * c N k y = mu
  diag : -y - c N k y ≠ 0

include G in
private theorem facts (h : Roots k lam mu x y) : Facts N k mu x y := by
  have hn : (k : ℝ) + 1 < N := by exact_mod_cast G.noncomplete
  have hk : (mu : ℝ) < k := by exact_mod_cast G.mu_lt
  have hm : (0 : ℝ) < mu := by exact_mod_cast G.mu_pos
  have hn0 : (0 : ℝ) < N := by linarith
  have hxy : x * y < 0 := by linarith [h.prod]
  have hl : (lam : ℝ) + 1 < k := by
    have ht := G.parameters.symm ▸
      (mul_pos (by linarith : 0 < (N : ℝ) - k - 1) hm)
    nlinarith
  have hf : ((k : ℝ)-x)*(k-y) = N * (mu : ℝ) := by
    linear_combination G.parameters - (k : ℝ) * h.sum + h.prod
  have hx : x < k := by
    by_contra! h'
    have hy : y < 0 := neg_of_mul_neg_right hxy (by linarith)
    nlinarith [mul_pos hn0 hm, mul_nonpos_of_nonpos_of_nonneg
      (show (k : ℝ) - x ≤ 0 by linarith) (show (0 : ℝ) ≤ k - y by linarith)]
  have hs : (N : ℝ) * c N k y = k - y := by unfold c; field_simp
  have hc : ((k : ℝ)-x) * c N k y = mu := by
    unfold c
    rw [← mul_div_assoc, hf, mul_div_cancel_left₀ _ hn0.ne']
  have hy : y + 1 ≠ 0 := by
    intro he
    nlinarith [h.sum, h.prod, congrArg (x * ·) he]
  refine ⟨hx, fun he => by subst y; nlinarith, mul_ne_zero (right_ne_zero_of_mul
    hxy.ne) hy, hs, hc, ?_⟩
  intro hd
  apply mul_ne_zero (show (k : ℝ) ≠ 0 by linarith) hy
  linear_combination -((k : ℝ)-x) * hd - hc + h.prod

private theorem AB (h : Roots k lam mu x y) : G.A * G.B y = x • G.B y := by
  unfold B
  rw [mul_sub, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul, G.AJ, G.square,
    show (k : ℝ)-mu = -(x*y) by linarith [h.prod], ← h.sum, ← (G.facts h).coeff]
  module

private theorem JB (h : Roots k lam mu x y) : J N * G.B y = 0 := by
  unfold B
  rw [mul_sub, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul, G.JA, JJ,
    smul_smul, mul_comm, (G.facts h).shift, sub_smul, sub_self]

private theorem BB (h : Roots k lam mu x y) :
    G.B y * G.B y = (x-y) • G.B y := by
  conv_lhs => lhs; unfold B
  rw [sub_mul, sub_mul, G.AB h, Matrix.smul_mul, one_mul, Matrix.smul_mul,
    G.JB h, smul_zero, sub_zero, sub_smul]

private theorem B_symm (y : ℝ) (i j) : G.B y i j = G.B y j i := by
  simp [B, J, G.symm i j, Matrix.one_apply, eq_comm (a := i) (b := j)]

private theorem B_diag (y : ℝ) (i) : G.B y i i = -y - c N k y := by
  simp [B, J, G.loopless]

private theorem B_mem (h : Roots k lam mu x y) (v) :
    G.B y *ᵥ v ∈ Module.End.eigenspace G.A.toLin' x := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, mulVec_mulVec, G.AB h,
    smul_mulVec]

/-- Trace of the projection onto the eigenspace with eigenvalue x. -/
theorem multiplicity (h : Roots k lam mu x y) :
    (x - y) * G.mult x = - (k : ℝ) - ((N : ℝ) - 1) * y := by
  have hf := G.facts h
  have hn := sub_ne_zero.mpr hf.ne
  have hp : LinearMap.IsProj (Module.End.eigenspace G.A.toLin' x)
      (Matrix.toLin' ((x - y)⁻¹ • G.B y)) := by
    constructor
    · intro v
      rw [Matrix.toLin'_apply, smul_mulVec]
      exact Submodule.smul_mem _ _ (G.B_mem h v)
    · intro v hv
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
      have hj : J N *ᵥ v = 0 := by
        have e := mulVec_mulVec v (J N) G.A
        rw [G.JA, smul_mulVec, hv, mulVec_smul] at e
        exact (smul_eq_zero.mp (show (x - k) • (J N *ᵥ v) = 0 by
          rw [sub_smul, e, sub_self])).resolve_left (sub_ne_zero.mpr hf.lt.ne)
      rw [Matrix.toLin'_apply, smul_mulVec, B, sub_mulVec, sub_mulVec, hv,
        smul_mulVec, one_mulVec, smul_mulVec, hj, smul_zero, sub_zero, ← sub_smul,
        inv_smul_smul₀ hn]
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq, trace_smul, smul_eq_mul] at ht
  change _ * (Module.finrank ℝ (Module.End.eigenspace G.A.toLin' x) : ℝ) = _
  rw [← ht, mul_inv_cancel_left₀ hn]
  simp only [Matrix.trace, diag_apply, G.B_diag, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  linarith [hf.shift]

/-- Linear functions and their pointwise products are spanned by the basis
and the products indexed by unordered pairs with repetition. -/
private theorem quadratic_span (V : Submodule ℝ (Fin N → ℝ)) :
    ∃ W : Submodule ℝ (Fin N → ℝ), V ≤ W ∧ (∀ u ∈ V, u * u ∈ W) ∧
      2 * Module.finrank ℝ W ≤ Module.finrank ℝ V * (Module.finrank ℝ V + 3) := by
  let f := Module.finrank ℝ V
  let b : Fin f → Fin N → ℝ := V.subtype ∘ Module.finBasis ℝ V
  have hb : Submodule.span ℝ (Set.range b) = V := by
    unfold b
    rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top]
  let q : Sym2 (Fin f) → Fin N → ℝ :=
    Sym2.lift ⟨fun i j => b i * b j, fun i j => mul_comm _ _⟩
  let p := Sum.elim b q
  let W := Submodule.span ℝ (Set.range p)
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [← hb, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  · intro u hu
    rw [← hb, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨a, rfl⟩ := hu
    rw [sum_mul]
    refine W.sum_mem fun i _ => ?_
    rw [mul_sum]
    refine W.sum_mem fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
    exact W.smul_mem _ (W.smul_mem _ (Submodule.subset_span ⟨Sum.inr s(i,j), rfl⟩))
  · have hd : Module.finrank ℝ W ≤ Fintype.card (Fin f ⊕ Sym2 (Fin f)) :=
      finrank_range_le_card p
    rw [Fintype.card_sum, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
      Nat.add_sub_cancel] at hd
    change 2 * Module.finrank ℝ W ≤ f * (f + 3)
    nlinarith [Nat.mul_div_le ((f + 1)*f) 2]

private theorem absolute (h : Roots k lam mu x y) :
    2 * N ≤ G.mult x * (G.mult x + 3) := by
  have hf := G.facts h
  let v := (G.B y).col
  let V := Module.End.eigenspace G.A.toLin' x
  have hv (i) : v i ∈ V := by
    simpa only [mulVec_single_one] using G.B_mem h (Pi.single i 1)
  obtain ⟨W, hw, hq, hd⟩ := quadratic_span V
  have ho : (1 : Fin N → ℝ) ∈ W := by
    apply (W.smul_mem_iff (mul_ne_zero (sub_ne_zero.mpr hf.ne) hf.diag)).mp
    have hs : ((x-y) * (-y - c N k y)) • (1 : Fin N → ℝ) = ∑ i, v i * v i := by
      funext j
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
        Pi.mul_apply, v, col_apply]
      rw [← G.B_diag y j, ← smul_eq_mul, ← Matrix.smul_apply, ← G.BB h, Matrix.mul_apply]
      exact sum_congr rfl fun i _ => by rw [G.B_symm y i j]
    rw [hs]
    exact W.sum_mem fun i _ => hq _ (hv i)
  have ht : W = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    apply (W.smul_mem_iff hf.sep).mp
    have he : (y * (y+1)) • (Pi.single i 1 : Fin N → ℝ) =
        v i * v i + (2 * c N k y - 1) • v i +
          (c N k y ^ 2 - c N k y) • (1 : Fin N → ℝ) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [v, G.B_diag]
        ring
      · rcases G.zero_one j i with ha | ha <;>
          simp [v, B, J, hj, ha] <;> ring
    rw [he]
    exact W.add_mem (W.add_mem (hq _ (hv i)) (W.smul_mem _ (hw (hv i)))) (W.smul_mem _ ho)
  rw [ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at hd
  exact hd

theorem _root_.srg_absolute_bound (h : Roots k lam mu x y) :
    2 * N ≤ G.mult x * (G.mult x + 3) ∧ 2 * N ≤ G.mult y * (G.mult y + 3) :=
  ⟨G.absolute h, G.absolute h.swap⟩

/-- The Hadamard square acts by a scalar on the same eigenspace. -/
private theorem hadamard_action (h : Roots k lam mu x y) :
    (G.B y ⊙ G.B y) * G.B y =
      (y^2 + 2*y*c N k y + (1 - 2*c N k y)*x) • G.B y := by
  have he : G.B y ⊙ G.B y =
      (y^2 + 2*y*c N k y) • (1 : Matrix (Fin N) (Fin N) ℝ) +
      (1 - 2*c N k y) • G.A + (c N k y)^2 • J N := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [G.B_diag, J, G.loopless]
      ring
    · rcases G.zero_one i j with ha | ha <;> simp [B, J, hij, ha] <;> ring
  rw [he, add_mul, add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul,
    G.AB h, Matrix.smul_mul, G.JB h, smul_zero, add_zero, smul_smul, ← add_smul]

include G in
private theorem krein (h : Roots k lam mu x y) :
    ((k : ℝ) + x) * (y+1)^2 ≥ (x+1) * (k + x + 2*x*y) := by
  have hf := G.facts h
  have ht : (G.B y)ᴴ = G.B y := by
    ext i j
    simp [G.B_symm y j i]
  have hb := posSemidef_conjTranspose_mul_self (G.B y)
  rw [ht, G.BB h] at hb
  have hp := hb.hadamard hb
  rw [smul_hadamard, hadamard_smul] at hp
  have hq := hp.conjTranspose_mul_mul_same (G.B y)
  rw [ht, mul_assoc, Matrix.smul_mul, Matrix.smul_mul, G.hadamard_action h,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, G.BB h] at hq
  let i : Fin N := ⟨0, by have := G.noncomplete; omega⟩
  have hd := hb.diag_nonneg (i := i)
  have he := hq.diag_nonneg (i := i)
  simp only [Matrix.smul_apply, smul_eq_mul, G.B_diag] at hd he
  have hd' := lt_of_le_of_ne hd (mul_ne_zero (sub_ne_zero.mpr hf.ne) hf.diag).symm
  rw [← mul_assoc (x-y) (x-y), ← sq] at he
  have hn := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_right he (sq_pos_of_ne_zero (sub_ne_zero.mpr hf.ne))) hd'
  have hc : ((k : ℝ) - x) * c N k y = k + x*y := by rw [hf.coeff, h.prod]; ring
  have hs := mul_nonneg (sub_nonneg.mpr hf.lt.le) hn
  linear_combination hs + 2*(y-x) * hc

include G in
theorem _root_.srg_krein_conditions (h : Roots k lam mu x y) :
    ((k : ℝ) + x) * (y+1)^2 ≥ (x+1) * (k + x + 2*x*y) ∧
    ((k : ℝ) + y) * (x+1)^2 ≥ (y+1) * (k + y + 2*x*y) :=
  ⟨G.krein h, by simpa only [mul_assoc, mul_comm y x] using G.krein h.swap⟩

end SRG

/-- Each pair is tight if every degree lies at either equality point of the square. -/
theorem book_boundary_exact {N m n : ℕ} (G : BookGraph N m n)
    (hN : N = 2*(m+n)+1)
    (hp : ∀ i, G.deg i = (m : ℤ)+n ∨ 3*G.deg i = 4*(m : ℤ)+2*n) (i j) :
    G.E i j = 0 := by
  have hs (v) : (6 * G.deg v - 3 * ((N : ℤ) - 1) + ((n : ℤ) - m)) ^ 2 =
      ((n : ℤ) - m)^2 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    rcases hp v with hv | hv <;> omega
  have hb := goodman_identity N m n G
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (N : ℤ) - 2 * ((m : ℤ) + n) - 1 = 0 by omega, mul_zero, zero_add] at hb
  have hw : G.W = 0 := by omega
  have hi := (sum_eq_zero_iff_of_nonneg fun v _ => G.w_nonneg v).mp hw i (mem_univ i)
  exact (sum_eq_zero_iff_of_nonneg fun v _ => G.E_nonneg i v).mp hi j (mem_univ j)

theorem book_boundary_counts {N m n : ℕ} (G : BookGraph N m n)
    (hN : N = 2*(m+n)+1)
    (hp : ∀ i, G.deg i = (m : ℤ)+n ∨ 3*G.deg i = 4*(m : ℤ)+2*n) (i j) (hij : i ≠ j) :
    (G.A i j = 1 → G.A2 i j = (m : ℤ) - 1) ∧
    (G.A i j = 0 →
      (∑ l, if l ≠ i ∧ l ≠ j ∧ G.A i l = 0 ∧ G.A l j = 0 then (1 : ℤ) else 0) =
        (n : ℤ) - 1) := by
  have he := book_boundary_exact G hN hp i j
  constructor
  · intro ha
    simp [BookGraph.E, hij, ha] at he
    omega
  intro ha
  simp [BookGraph.E, hij, ha] at he
  have ht (l) :
      (if l ≠ i ∧ l ≠ j ∧ G.A i l = 0 ∧ G.A l j = 0 then (1 : ℤ) else 0) =
      1 - G.A i l - G.A j l + G.A i l * G.A l j -
        (if l = i then 1 else 0) - (if l = j then 1 else 0) := by
    by_cases hi : l = i
    · simp [hi, hij, G.loopless, G.symm j i, ha]
    by_cases hj : l = j
    · simp [hj, hij.symm, G.loopless, ha]
    rw [G.symm j l]
    rcases G.zero_one i l with h | h <;> rcases G.zero_one l j with g | g <;>
      simp [hi, hj, h, g]
  simp only [ht, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, if_true]
  unfold BookGraph.A2 BookGraph.deg at he
  omega

private noncomputable def boundarySRG {N m n k mu : ℕ} (G : BookGraph N m n)
    (hm : 1 ≤ m) (hN : N = 2*(m+n)+1) (hk : k+1 < N)
    (hb : k = m+n ∨ 3*k = 4*m+2*n) (hr : ∀ i, G.deg i = (k : ℤ))
    (hmu : (mu : ℤ) = 2*(k : ℤ)-N+n+1) (hm0 : 0 < mu) (hmk : mu < k) :
    SRG N k (m-1) mu where
  A := of fun i j => (G.A i j : ℝ)
  symm i j := by simp [G.symm i j]
  loopless i := by simp [G.loopless]
  zero_one i j := by rcases G.zero_one i j with h | h <;> simp [h]
  regular i := by simpa [BookGraph.deg] using congrArg (Int.cast : ℤ → ℝ) (hr i)
  common i j hij := by
    have he := book_boundary_exact G hN (fun v => by rw [hr]; omega) i j
    have hs : (∑ l, (G.A i l : ℝ) * (G.A l j : ℝ)) = (G.A2 i j : ℝ) := by
      simp [BookGraph.A2]
    simp only [Matrix.mul_apply, of_apply, hs]
    rcases G.zero_one i j with ha | ha
    · simp [BookGraph.E, hij, ha, hr] at he
      simp [ha, show G.A2 i j = (mu : ℤ) by omega]
    · simp [BookGraph.E, hij, ha] at he
      simp [ha, show G.A2 i j = (↑(m-1 : ℕ) : ℤ) by omega]
  noncomplete := hk
  mu_pos := hm0
  mu_lt := hmk

noncomputable def top_regular_srg (d m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d) :
    SRG (4*m + 2*d + 1) (2*m+d) (m-1) (m+d) :=
  boundarySRG G hm (by omega) (by omega) (by omega) (fun i => by have := hp i; omega)
    (by omega) (by omega) (by omega)

noncomputable def bot_regular_srg (a m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*a + 1) m (m+3*a))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + 2*a) :
    SRG (4*m + 6*a + 1) (2*m+2*a) (m-1) (m+a) :=
  boundarySRG G hm (by omega) (by omega) (by omega) (fun i => by have := hp i; omega)
    (by omega) (by omega) (by omega)

theorem bot_regular_odd_two_dvd (a m : ℕ) (ha : 3 ≤ a) (ho : Odd a) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*a + 1) m (m+3*a))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + 2*a) :
    ∃ t : ℕ, t^2 = 4*m + 6*a + 1 + a^2 ∧ 2*t ∣ a*(a^2-1) := by
  obtain ⟨t, ht, _⟩ := bot_regular_forces_srg_div a m (by omega) hm G hp
  refine ⟨t, ht, ?_⟩
  have he : Even t := by
    apply (Nat.even_pow.mp (show Even (t^2) from ?_)).1
    rw [ht]
    obtain ⟨b, hb⟩ := ho
    rw [hb]
    ring_nf
    rw [Nat.even_iff]
    omega
  let H := bot_regular_srg a m hm G hp
  let x := ((t : ℝ) - a - 1)/2
  let y := (-(t : ℝ) - a - 1)/2
  have hs : (t : ℝ)^2 = 4*m + 6*(a : ℝ) + 1 + a^2 := by exact_mod_cast ht
  have hr : SRG.Roots (2*m+2*a) (m-1) (m+a) x y := by
    constructor <;> unfold x y <;> push_cast [Nat.cast_sub hm]
    · ring
    · nlinarith
  have hf := H.multiplicity hr
  let f := H.mult x
  change (x-y) * (f : ℝ) = _ at hf
  unfold x y at hf
  push_cast at hf
  obtain ⟨u, hu⟩ := he
  have hu' : (t : ℝ) = u + (u : ℝ) := by exact_mod_cast hu
  have eq : a*(a^2-1) + 2*t*f = 2*t*(2*m+3*a+a*u) := by
    apply Nat.cast_injective (R := ℝ)
    push_cast [Nat.cast_sub (show 1 ≤ a^2 by nlinarith)]
    linear_combination 2 * hf - (a : ℝ) * hs + (a : ℝ) * t * hu'
  rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right (2*t) f), eq]
  exact Nat.dvd_mul_right _ _

/-! Arithmetic at the two regular boundaries. -/

theorem gap9_bot_regular_forces_2_or_29 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m+19) m (m+9)) (hp : ∀ i, G.deg i = 2*(m : ℤ)+6) :
    m = 2 ∨ m = 29 := by
  obtain ⟨t, ht, hd⟩ := bot_regular_odd_two_dvd 3 m le_rfl (by decide) hm G hp
  have h : t ∣ 12 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  have hle : t ≤ 12 := Nat.le_of_dvd (by decide) h
  interval_cases t <;> omega

private theorem two_prime_divisors {t p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : t ∣ p*q) : t = 1 ∨ t = p ∨ t = q ∨ t = p*q := by
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp

theorem gap10_top_regular_forces_2520_or_63726 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m+21) m (m+10)) (hp : ∀ i, G.deg i = 2*(m : ℤ)+10) :
    m = 2520 ∨ m = 63726 := by
  obtain ⟨t, ho, ht, hd⟩ := top_regular_forces_srg_div 10 m (by decide) (by decide) hm G hp
  have h : t ∣ 5*101 := ho.coprime_two_left.symm.dvd_of_dvd_mul_left hd
  rcases two_prime_divisors (by decide) (by decide) h with rfl | rfl | rfl | rfl <;> omega

private theorem no_srg81 (H : SRG 81 40 13 26) : False := by
  have hr : SRG.Roots 40 13 26 1 (-14) := by constructor <;> norm_num
  have ht := H.multiplicity hr.swap
  have hg : H.mult (-14) = 8 := by
    exact_mod_cast (show (H.mult (-14) : ℝ) = 8 by norm_num at ht; linarith)
  have he := (srg_absolute_bound H hr).2
  rw [hg] at he
  omega

theorem gap12_top_regular_forces_four (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m+25) m (m+12)) (hp : ∀ i, G.deg i = 2*(m : ℤ)+12) :
    m = 168 ∨ m = 1850 ∨ m = 5214 ∨ m = 47264 := by
  have hn : m ≠ 14 := by
    rintro rfl
    exact no_srg81 (top_regular_srg 12 14 hm G hp)
  obtain ⟨t, ho, ht, hd⟩ := top_regular_forces_srg_div 12 m (by decide) (by decide) hm G hp
  have h : t ∣ 3*(5*29) := (ho.coprime_two_left.symm.pow_right 2).dvd_of_dvd_mul_left hd
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hu with rfl | rfl <;>
    rcases two_prime_divisors (by decide) (by decide) hv with rfl | rfl | rfl | rfl <;> omega

private theorem large_divisor_sixty {t : ℕ} (h : t ∣ 60) (ht : 41 < t^2) :
    t = 10 ∨ t = 12 ∨ t = 15 ∨ t = 20 ∨ t = 30 ∨ t = 60 := by
  have hd : ∀ i : Fin 61, i.val ∣ 60 → 41 < i.val^2 →
      i.val = 10 ∨ i.val = 12 ∨ i.val = 15 ∨ i.val = 20 ∨ i.val = 30 ∨ i.val = 60 := by decide
  exact hd ⟨t, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h ht

theorem gap12_bot_regular_forces_46 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m+25) m (m+12)) (hp : ∀ i, G.deg i = 2*(m : ℤ)+8) :
    m = 46 := by
  obtain ⟨t, ht, hd⟩ := bot_regular_forces_srg_div 4 m (by decide) hm G hp
  rcases large_divisor_sixty hd (by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem gap14_top_regular_forces_9646_or_475354 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m+29) m (m+14)) (hp : ∀ i, G.deg i = 2*(m : ℤ)+14) :
    m = 9646 ∨ m = 475354 := by
  obtain ⟨t, ho, ht, hd⟩ := top_regular_forces_srg_div 14 m (by decide) (by decide) hm G hp
  have h : t ∣ 7*197 := ho.coprime_two_left.symm.dvd_of_dvd_mul_left hd
  rcases two_prime_divisors (by decide) (by norm_num) h with rfl | rfl | rfl | rfl <;> omega

theorem gap15_bot_regular_forces_five (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m+31) m (m+15)) (hp : ∀ i, G.deg i = 2*(m : ℤ)+10) :
    m = 11 ∨ m = 22 ∨ m = 86 ∨ m = 211 ∨ m = 886 := by
  obtain ⟨t, ht, hd⟩ := bot_regular_odd_two_dvd 5 m (by decide) (by decide) hm G hp
  have h : t ∣ 60 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  rcases large_divisor_sixty h (by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem roots63 : SRG.Roots 22 1 11 1 (-11) := by constructor <;> norm_num

theorem gap27_bot_regular_m2_impossible (G : BookGraph 63 2 29)
    (hp : ∀ i, G.deg i = 22) : False := by
  let H := bot_regular_srg 9 2 (by decide) G hp
  have ht := H.multiplicity roots63.swap
  have hg : H.mult (-11) = 7 := by
    exact_mod_cast (show (H.mult (-11) : ℝ) = 7 by norm_num at ht; linarith)
  have he := (srg_absolute_bound H roots63).2
  rw [hg] at he
  norm_num at he

theorem gap27_bot_regular_m2_impossible_krein (G : BookGraph 63 2 29)
    (hp : ∀ i, G.deg i = 22) : False := by
  have he := (srg_krein_conditions (bot_regular_srg 9 2 (by decide) G hp) roots63).2
  norm_num at he
