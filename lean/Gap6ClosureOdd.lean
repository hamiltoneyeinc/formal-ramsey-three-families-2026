import UniversalRamsey
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases

open Finset
namespace UniversalCompass.BookGraph

variable {N m n : ℕ}

private theorem even_sym (M : Fin N → Fin N → ℤ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 0) :
    Even (∑ i, ∑ j, M i j) := by
  let f := fun i j => if i < j then M i j else 0
  have he (i j) : M i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.not_gt]
    · subst j; simp [f, hd]
    · simp [f, h, h.not_gt, hs j i]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]

private lemma eqrow {α : Type} {s : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    {i : α} (hi : i ∈ s) : f i = g i := by
  have b := single_le_sum (s := s) (f := fun j => g j - f j)
    (fun j hj => sub_nonneg.mpr (h j hj)) hi
  rw [sum_sub_distrib] at b
  have := h i hi
  omega

private lemma row0 {α : Type} {s : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i = 0)
    {i : α} (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((single_le_sum h hi).trans hs.le) (h i hi)

variable (G : BookGraph (4*m + 13) m (m + 6))
local notation "V" => Fin (4*m + 13)
local notation "p" => (2*(m : ℤ) + 5)
local notation "vN" => (4*(m : ℤ) + 13)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma params :
    G.bC p = m + 4 ∧ G.aC p = 5 ∧ G.hC p = m + 1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma totalW : G.W = 3*(vN - G.Q p) := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private lemma rowW (i : V) :
    G.w i = 3 + G.T p - 3*G.x p i - G.x p i ^ 2 - 2*G.S p i := by
  rw [G.compass_row p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  ring

private lemma aw (i : V) : 2 * (∑ j, G.A i j * G.w j) =
    3*vN + 12 - vN * G.x p i - 9 * G.x p i ^ 2 - 2 * G.x p i ^ 3 +
    G.T p - 4 * G.Q p + 2 * G.U p i - (7 + 2 * G.x p i) * G.w i + 4 * G.R p i := by
  obtain ⟨hb, ha, hh, hc, hl⟩ := G.params
  rw [G.two_Aw_identity p, hb, ha, hh, hc, hl]
  ring

private lemma oddT : G.T p % 2 = 1 := by
  have he := Int.even_iff.mp (even_sym G.A G.symm G.loopless)
  change (∑ i, G.deg i) % 2 = 0 at he
  have ho := Int.odd_iff.mp ((show Odd (↑(4*m + 13) : ℤ) from Int.odd_iff.mpr (by omega)).mul
    (show Odd p from Int.odd_iff.mpr (by omega)))
  simp only [T, x, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

private lemma evenW (i : V) : G.w i % 2 = 0 := by
  have he := Int.even_iff.mp (Int.even_mul_succ_self (G.x p i))
  have hs : G.x p i * (G.x p i + 1) = G.x p i ^ 2 + G.x p i := by ring
  rw [G.rowW]
  have := G.oddT
  omega

private lemma convex (a : ℤ) : 0 ≤ a^2 + a := by
  rcases show a ≤ -1 ∨ 0 ≤ a by omega with e|e <;> nlinarith

private lemma off (i : V) : G.x p i ^ 2 + G.x p i ≤ G.Q p + G.T p := by
  unfold Q T
  rw [← sum_add_distrib]
  exact single_le_sum (f := fun j => G.x p j ^ 2 + G.x p j) (fun k _ => convex _) (mem_univ i)

private lemma highSum (i : V) (mx : ∀ j, G.x p j ≤ G.x p i) :
    2 * (∑ j, G.A i j * G.w j) ≤ 3*vN + 15 - (vN+3)*G.x p i -
      10*G.x p i ^ 2 - 2*G.x p i ^ 3 + -2*G.Q p + (2*G.x p i-8)*G.w i := by
  have hr : G.R p i ≤ G.x p i * G.w i := by
    rw [w, mul_sum]
    exact sum_le_sum fun j _ => by rw [mul_comm (G.x p i)]; exact mul_le_mul_of_nonneg_left (mx j) (G.E_nonneg i j)
  have hu : G.U p i - G.S p i ≤ G.Q p - G.T p := by
    unfold U S Q T
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a
    · rw [a]; linarith [convex (-G.x p j)]
    · simp [a]
  linarith only [G.aw i, G.rowW i, hr, hu]

private def red (i : V) := ∑ j, G.A i j * G.E i j
private def sqE (i : V) := ∑ j, G.E i j ^ 2
private def inside (i j : V) := ∑ k, G.A i k * G.E k j
private def cut (i : V) := ∑ j, G.A i j * (G.w j - G.inside i j)

-- The deficit across the red neighborhood counts each crossing pair once.
private lemma cutBounds (i : V) :
    G.red i ≤ G.cut i ∧ 2 * G.cut i + 2 * (G.w i - G.red i) ≤ G.W := by
  let f := fun j k => G.A i j * (1 - G.A i k) * G.E j k
  have hc : G.cut i = ∑ j, ∑ k, f j k := by
    unfold cut w inside
    apply sum_congr rfl
    intro j _
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun k _ => by unfold f; rw [G.E_symm k j]; ring
  rw [hc]
  constructor
  · apply sum_le_sum
    intro j _
    have hf (k : V) (_ : k ∈ univ) : 0 ≤ f j k := by
      unfold f
      exact mul_nonneg (mul_nonneg (G.a0 i j) (by have := G.zero_one i k; omega)) (G.E_nonneg j k)
    simpa [f,G.loopless,G.E_symm j i] using single_le_sum hf (mem_univ i)
  let b := fun j k => if i = k then G.E i j - G.A i j * G.E i j else 0
  have hb : G.w i - G.red i = ∑ j, ∑ k, b j k := by simp [b,w,red,sum_sub_distrib]
  have h (j k) : f j k + f k j + (b j k + b k j) ≤ G.E j k := by
    unfold f b
    by_cases hj : i = j
    · subst j
      by_cases hk : i = k
      · subst k; simp [G.ed]
      rw [if_neg hk, if_pos rfl, G.loopless, G.E_symm k i]; exact le_of_eq (by ring)
    by_cases hk : i = k
    · subst k
      rw [if_pos rfl, if_neg hj, G.loopless, G.E_symm j i]; exact le_of_eq (by ring)
    rw [if_neg hk, if_neg hj, G.E_symm k j]
    rcases G.zero_one i j with u|u <;> rcases G.zero_one i k with v|v <;>
      rw [u,v] <;> linarith [G.E_nonneg j k]
  have hs := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun k _ => h j k
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun j k => f k j),sum_comm (f := fun j k => b k j)] at hs
  rw [hb]
  unfold W w
  linarith only [hs]

-- Multiplying the commutator by the adjacency row evaluates the cut
-- using only the offsets and the first two moments of the deficit row.
private lemma cutEq (i : V) :
    4 * G.cut i = vN * (G.x p i ^ 2 + 4*G.x p i + 3) - 4*(G.Q p + G.T p) +
      4*G.sqE i + (8*G.x p i+20)*G.red i + 3*G.x p i ^ 2 -
      (4*G.x p i+8)*G.w i - 3 := by
  obtain ⟨hb,ha,hh,_,_⟩ := G.params
  let f := fun j => ∑ k, G.E i k * G.A k j
  have hf : ∑ j, G.A i j * f j = ∑ j, G.E i j * G.A2 i j := by
    simp only [f,A2,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [G.symm j k]; ring
  have pt (j) :
      G.A i j * G.inside i j - G.A i j * f j + G.E i j * G.A2 i j =
      ((m : ℤ)+4+G.x p i)*G.E i j + G.E i j * G.x p j -
      (5+2*G.x p i)*(G.A i j * G.E i j) - G.E i j ^ 2 +
      (G.S p i-G.x p i)*G.A i j - G.A i j*G.S p j + G.A i j*G.x p j := by
    by_cases h : i = j
    · subst j; simp [G.loopless,G.ed]
    have c := G.commutator_eq p i j
    rw [sum_sub_distrib, hh] at c
    change G.inside i j - f j = _ at c
    rw [G.A2_eq p, hb,ha,if_neg h] at c ⊢
    rcases G.zero_one i j with a|a
    · rw [a]; ring
    rw [a] at c ⊢
    linear_combination c
  have s := sum_congr (s₁ := univ) rfl (fun j _ => pt j)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hf,sub_add_cancel,G.A2x_identity p,hb,ha,hh] at s
  change ∑ j, G.A i j * G.inside i j =
    ((m : ℤ)+4+G.x p i)*G.w i + G.R p i - (5+2*G.x p i)*G.red i - G.sqE i +
    (G.S p i-G.x p i)*G.deg i - _ + G.S p i at s
  rw [cut]
  simp only [mul_sub,sum_sub_distrib,s,G.dx]
  linear_combination 2 * G.aw i - (4*(m : ℤ)+22+4*G.x p i) * G.rowW i

private lemma cost (i : V) : G.w i ≤ G.sqE i := by
  apply sum_le_sum
  intro j _
  linarith [convex (-G.E i j)]

private lemma offsetBounds (i : V) :
    G.Q p ≤ vN ∧ G.x p i ^ 2 ≤ G.Q p ∧ G.w i ≤ 3 - 3*G.x p i - G.x p i ^ 2 + G.Q p := by
  have nw : 0 ≤ G.W := sum_nonneg fun j _ => G.w_nonneg j
  have h : G.T p - 2*G.S p i ≤ G.Q p := by
    rw [T,S,Q,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a <;> rw [a] <;> linarith [convex (G.x p j),convex (-G.x p j)]
  exact ⟨by linarith [G.totalW], single_le_sum (f := fun j => G.x p j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i), by linarith [G.rowW i]⟩

private lemma highRegular (ub : m ≤ 15) (v : V) (hv : 1 ≤ G.x p v) :
    ∀ j, G.x p j = 1 := by
  obtain ⟨i,_,mx⟩ := exists_max_image univ (G.x p) ⟨v,mem_univ _⟩
  have hi := hv.trans (mx v (mem_univ _))
  have hs := G.highSum i (fun j => mx j (mem_univ _))
  have nn := sum_nonneg (s := univ) (fun j _ => mul_nonneg (G.a0 i j) (G.w_nonneg j))
  obtain ⟨qn,qi,wi⟩ := G.offsetBounds i
  have hi' : G.x p i ≤ 8 := by by_contra! h; nlinarith [show 9 ≤ G.x p i by omega]
  have cr := (G.cutBounds i).2
  rw [G.totalW] at cr
  have ce := G.cutEq i
  have rr : 0 ≤ G.red i := sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (G.E_nonneg i j)
  have tq : G.T p ≤ G.Q p := sum_le_sum fun j _ => by linarith [convex (-G.x p j)]
  have we := G.cost i
  have wn := G.w_nonneg i
  have i1 : G.x p i = 1 := by
    interval_cases G.x p i <;> first | rfl | linarith only [hs,nn,qn,qi,wi,cr,ce,rr,tq,we,wn]
  rw [i1] at hs ce
  have t : ∑ _ : V, (1 : ℤ) ≤ G.T p := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    push_cast
    linarith only [hs,nn,cr,ce,rr,tq,we,wn,qn]
  exact fun j => eqrow (f := G.x p) (g := fun _ => 1)
    (fun k _ => (mx k (mem_univ _)).trans i1.le) t (mem_univ j)

-- The multiplicity of the larger restricted eigenvalue is the trace of its projector.
private lemma multiplicity (A : Fin N → Fin N → ℝ) (d a u : ℝ)
    (hn : (0 : ℝ) < N) (hs : 0 < a^2 + 4*(d-u))
    (diag : ∀ i, A i i = 0) (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, ∑ j, A i j = d)
    (sq : ∀ i j, ∑ k, A i k * A k j = u - a*A i j + (if i = j then d-u else 0))
    (rel : d^2 + a*d = N*u + (d-u)) :
    ∃ k : ℕ, (2*(k : ℝ) - (N-1 : ℝ))^2 * (a^2+4*(d-u)) =
      ((N-1 : ℝ)*a-2*d)^2 := by
  let s := Real.sqrt (a^2+4*(d-u))
  have sp : 0 < s := Real.sqrt_pos.2 hs
  have ss : s^2 = a^2+4*(d-u) := Real.sq_sqrt hs.le
  let b := (2*d+a+s) / N
  have bn : b*N = 2*d+a+s := div_mul_cancel₀ _ hn.ne'
  have bb : b*(2*d+a-s) = 4*u := by
    apply mul_right_cancel₀ hn.ne'
    linear_combination (2*d+a-s)*bn + 4*rel - ss
  let C := fun i j => 2*A i j - b + (if i = j then a+s else 0)
  have col (j) : ∑ i, A i j = d := by rw [← row j]; exact sum_congr rfl fun i _ => sym i j
  have prod (i j k) : C i k * C k j =
      4*(A i k * A k j) - 2*b*A i k - 2*b*A k j + b^2 +
      (if i = k then (a+s)*C k j else 0) +
      (if k = j then (a+s)*(2*A i k - b) else 0) := by
    unfold C
    split_ifs <;> ring
  have mulC (i j) : ∑ k, C i k * C k j = (2*s) * C i j := by
    simp only [prod, sum_add_distrib, sum_sub_distrib, ← mul_sum, sq, col, row,
      sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold C
    split
    · linear_combination b*bn - bb - ss
    · linear_combination b*bn - bb
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (2*s)⁻¹*C i j
  have idem : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = _
    rw [← Matrix.toLin'_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, mul_mul_mul_comm (2*s)⁻¹ _ (2*s)⁻¹,
      ← mul_sum, mulC]
    have nz : 2*s ≠ 0 := by positivity
    rw [mul_assoc, inv_mul_cancel_left₀ nz]
  have tr := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idem).trace
  rw [Matrix.trace_toLin'_eq] at tr
  let k := Module.finrank ℝ (LinearMap.range P.toLin')
  change P.trace = (k : ℝ) at tr
  simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply, C, diag, mul_zero,
    if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tr
  have tk : (2*(k : ℝ) - (N-1 : ℝ))*s = (N-1 : ℝ)*a-2*d := by
    rw [← mul_assoc, mul_comm (N : ℝ), mul_assoc] at tr
    have e := congrArg (fun x : ℝ => 2*s*x) tr
    rw [mul_inv_cancel_left₀ (by positivity : 2*s ≠ 0)] at e
    linear_combination -e - bn
  refine ⟨k, ?_⟩
  rw [← ss, ← mul_pow, tk]

private lemma nonregular (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15) (r : ℤ) (hr : r = -1 ∨ r = 1)
    (reg : ∀ i, G.x p i = r) : False := by
  have hq : G.Q p = vN := by
    have e (i : V) : G.x p i ^ 2 = 1 := by rw [reg]; rcases hr with h|h <;> rw [h] <;> decide
    simp [Q,e]
  have hw (i) : G.w i = 0 := row0 (s := univ) (f := G.w) (fun j _ => G.w_nonneg j)
    (show G.W = 0 by rw [G.totalW,hq]; ring) (mem_univ i)
  have he (i j) : G.E i j = 0 := row0 (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k)
    (hw i) (mem_univ j)
  let d := p + r
  let u := (m : ℤ) + 4 + 2*r
  let a := 5 + 2*r
  have sq (i j : V) : ∑ k, (G.A i k : ℝ) * G.A k j =
      (u : ℝ) - a*G.A i j + (if i = j then (d : ℝ)-u else 0) := by
    have h := G.A2_eq p i j
    rw [reg, reg, (G.params).1, (G.params).2.1, (G.params).2.2.1, he] at h
    have h' : G.A2 i j = u - a*G.A i j + (if i = j then d-u else 0) := by
      unfold d u a
      rw [h]; split <;> ring
    unfold A2 at h'
    exact_mod_cast h'
  have row (i : V) : ∑ j, (G.A i j : ℝ) = d := by
    have h : G.deg i = d := by rw [G.dx,reg]
    unfold deg at h
    exact_mod_cast h
  have num : 0 < (a : ℝ)^2 + 4*(d-u : ℝ) ∧ (d : ℝ)^2 + a*d =
      (↑(4*m+13) : ℝ)*u + (d-u : ℝ) := by
    unfold a d u
    rcases size with h|h|h|h|h <;> rcases hr with e|e <;> norm_num [h,e]
  obtain ⟨k,hk⟩ := multiplicity (fun i j => (G.A i j : ℝ)) d a u (by positivity)
    num.1 (by simp [G.loopless]) (by intros i j; rw [G.symm]) row sq num.2
  have z : (2*(k : ℤ)-(vN-1))^2 * (a^2+4*(d-u)) = ((vN-1)*a-2*d)^2 := by
    push_cast at hk
    exact_mod_cast hk
  unfold d u a at z
  rcases size with h|h|h|h|h <;> rcases hr with e|e <;> norm_num [h,e] at z <;> omega

private lemma twoDeficits (i j k : V) (ne : j ≠ k) : G.E i j + G.E i k ≤ G.w i := by
  rw [w, ← add_sum_erase _ _ (mem_univ j)]
  exact add_le_add_right (single_le_sum (f := G.E i) (fun l _ => G.E_nonneg i l)
    (mem_erase.mpr ⟨ne.symm, mem_univ k⟩)) _

private def spread (i j : V) := ∑ k, G.E i k * G.A k j

private lemma spread_sq (i : V) :
    ∑ j, G.spread i j ^ 2 = ∑ j, G.E i j * ∑ k, G.E i k * G.A2 j k := by
  simp only [spread,pow_two,A2,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [G.symm k l]; ring

-- When only u has offset -1 the deficit row at u has weight four.
-- A double deficit at a nonneighbor exhausts that vertex's entire row.
private lemma singleton (lb : 7 ≤ m) (u : V) (xu : G.x p u = -1)
    (rest : ∀ j, j ≠ u → G.x p j = 0) : False := by
  have xx (j) : G.x p j = if j = u then -1 else 0 := by
    split
    · subst j; exact xu
    · exact rest j ‹_›
  have ht : G.T p = -1 := by simp [T,xx]
  have hq : G.Q p = 1 := by simp [Q,xx,ite_pow]
  have hs (j) : G.S p j = -G.A u j := by simp [S,xx,mul_ite,G.symm j u]
  have du : G.deg u = p-1 := by rw [G.dx,xu]; ring
  have wu : G.w u = 4 := by rw [G.rowW,ht,xu,hs,G.loopless]; decide
  have wz (j) (hj : j ≠ u) : G.w j = 2+2*G.A u j := by rw [G.rowW,ht,rest j hj,hs]; ring
  have cn := G.cutEq u
  rw [ht,hq,xu,wu] at cn
  have f0 (j) : 0 ≤ G.spread u j := sum_nonneg fun k _ => mul_nonneg (G.E_nonneg u k) (G.a0 k j)
  have f4 (j) : G.spread u j ≤ 4 := by
    refine le_trans ?_ wu.le
    exact sum_le_sum fun k _ => mul_le_of_le_one_right (G.E_nonneg u k) (by have := G.zero_one k j; omega)
  have g0 (j) : 0 ≤ G.inside u j := sum_nonneg fun k _ => mul_nonneg (G.a0 u k) (G.E_nonneg k j)
  have comm (j) (hj : j ≠ u) :
      G.inside u j = G.spread u j + 4*G.A u j - 2 + G.E u j := by
    have h := G.commutator_eq p u j
    rw [sum_sub_distrib,G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,
      xu,rest j hj,if_neg hj.symm,hs,hs,G.loopless] at h
    unfold inside spread
    linarith only [h]
  have bounds (j) : G.E u j ≤ 2 ∧
      (0 < G.E u j → G.A u j = 1 ∨ G.E u j = 2 → G.spread u j = 0) ∧
      (j ≠ u → G.spread u j ≤ 4 - 2*G.A u j - 2*G.E u j) := by
    by_cases hj : j = u
    · subst j; simp [G.ed]
    have h : G.inside u j + G.E u j ≤ G.w j := by
      rw [w,← add_sum_erase _ _ (mem_univ u),inside,← add_sum_erase _ _ (mem_univ u),G.loopless,
        zero_mul,zero_add,G.E_symm j u,add_comm]
      apply add_le_add_right
      exact sum_le_sum fun k _ => by rw [G.E_symm j k]; rcases G.zero_one u k with a|a <;>
        simp [a,G.E_nonneg]
    rw [wz j hj,comm j hj] at h
    have := f0 j
    have := G.zero_one u j
    omega
  have q0 : 0 ≤ G.red u := sum_nonneg fun j _ => mul_nonneg (G.a0 u j) (G.E_nonneg u j)
  have q4 : G.red u ≤ 4 := by
    refine le_trans ?_ wu.le
    exact sum_le_sum fun j _ => by rcases G.zero_one u j with a|a <;> simp [a,G.E_nonneg]
  have fsum : ∑ j, G.spread u j = 4*p := by
    unfold spread
    rw [sum_comm]
    have e (k) : ∑ j, G.E u k * G.A k j = G.E u k * p := by
      rw [← mul_sum]
      by_cases h : k = u
      · subst k; simp [G.ed]
      rw [show ∑ j, G.A k j = p from sub_eq_zero.mp (rest k h)]
    simp_rw [e,← sum_mul]
    rw [show ∑ k, G.E u k = 4 from wu]
  have af : ∑ j, G.A u j * G.spread u j = 4*((m : ℤ)+3) - 4*G.red u - G.sqE u := by
    unfold spread
    simp only [mul_sum]
    rw [sum_comm]
    have e (k) : ∑ j, G.A u j * (G.E u k * G.A k j) =
        ((m : ℤ)+3)*G.E u k - 4*(G.A u k*G.E u k) - G.E u k^2 := by
      rw [show ∑ j, G.A u j * (G.E u k * G.A k j) = G.E u k * G.A2 u k from by
        rw [A2,mul_sum]; exact sum_congr rfl fun j _ => by rw [G.symm k j]; ring]
      by_cases hk : k = u
      · subst k; simp [G.ed]
      rw [G.A2_eq p,(G.params).1,(G.params).2.1,xu,rest k hk,if_neg (Ne.symm hk)]
      ring
    simp only [e,sum_sub_distrib,← mul_sum]
    change ((m : ℤ)+3)*G.w u - _ - _ = _
    rw [wu,mul_comm _ (4 : ℤ)]
    rfl
  have fu : G.spread u u = G.red u := sum_congr rfl fun j _ => by rw [G.symm j u,mul_comm]
  have upper : ∑ j, G.spread u j ^ 2 ≤
      16*(m : ℤ)+24+4*G.sqE u+6*G.red u+G.red u^2 := by
    have pt (j) : G.spread u j ^ 2 ≤ 6*G.spread u j - 4*(G.A u j * G.spread u j) - 8 +
        8*G.A u j + 4*G.E u j - 4*(G.A u j*G.E u j) +
        (if j = u then G.red u^2 - 6*G.red u + 8 else 0) := by
      by_cases hj : j = u
      · subst j; simp only [fu,G.ed,G.loopless,if_true]; exact le_of_eq (by ring)
      rw [if_neg hj]
      have h := (bounds j).2.2 hj
      have l := comm j hj
      have := g0 j
      have := G.E_nonneg u j
      have := f0 j
      have := f4 j
      rcases G.zero_one u j with a|a <;> rw [a] at h l ⊢ <;>
        interval_cases G.spread u j <;> omega
    have hh := sum_le_sum (s := univ) (fun j _ => pt j)
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,fsum,af,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true] at hh
    unfold deg at du
    unfold w at wu
    unfold red at *
    push_cast at hh
    linarith only [hh,du,wu]
  have eg (j) (hj : j ≠ u) : ∑ k, G.E u k * G.E j k ≤ G.w j - G.E u j := by
    rw [w,← add_sum_erase _ (G.E j) (mem_univ u),G.E_symm j u,add_sub_cancel_left,
      ← add_sum_erase _ _ (mem_univ u),G.ed,zero_mul,zero_add]
    apply sum_le_sum
    intro k hk
    have ne := (mem_erase.mp hk).1
    have t := G.twoDeficits k u j hj.symm
    rw [G.E_symm k u,G.E_symm k j,wz k ne] at t
    have h := (bounds k).2.2 ne
    have := f0 k
    have := G.zero_one u k
    have := G.E_nonneg j k
    by_cases z : G.E j k = 0
    · simp [z]
    exact mul_le_of_le_one_left (by omega) (by omega)
  have lower : 16*(m : ℤ)+60+((m : ℤ)+1)*G.sqE u - 2*G.red u -
      5*(∑ j, G.E u j * G.spread u j) ≤ ∑ j, G.spread u j ^ 2 := by
    have row (j) : (4*((m : ℤ)+4)-1)*G.E u j + ((m : ℤ)+1)*G.E u j^2 -
        2*(G.A u j*G.E u j) - 5*(G.E u j*G.spread u j) ≤
        G.E u j * ∑ k, G.E u k * G.A2 j k := by
      by_cases hj : j = u
      · subst j; simp [G.ed]
      by_cases nz : G.E u j = 0
      · simp [nz]
      have pt (k) : G.E u k * G.A2 j k = ((m : ℤ)+4)*G.E u k - 5*(G.E u k*G.A k j) -
          G.E u k*G.E j k + (if j = k then ((m : ℤ)+1)*G.E u j else 0) := by
        by_cases hk : k = u
        · subst k; simp [G.ed,hj]
        rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,
          rest j hj,rest k hk,G.symm k j]
        split_ifs <;> subst_vars <;> ring
      have b := eg j hj
      rw [wz j hj] at b
      simp only [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true]
      rw [show ∑ k, G.E u k = 4 from wu]
      unfold spread
      have en := G.E_nonneg u j
      nlinarith only [mul_le_mul_of_nonneg_left b en,
        mul_le_mul_of_nonneg_left (show 1 ≤ G.E u j by omega) en]
    rw [G.spread_sq]
    have h := sum_le_sum (s := univ) fun j _ => row j
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
    rw [show ∑ j, G.E u j = 4 from wu] at h
    unfold red sqE
    linarith only [h]
  have sq := G.cost u
  rw [wu] at sq
  have sq8 : G.sqE u ≤ 8 := by
    apply le_trans (b := 2*G.w u)
    · rw [w,mul_sum]
      exact sum_le_sum fun j _ => by nlinarith [(bounds j).1,G.E_nonneg u j]
    omega
  have ml := mul_nonneg (show 0 ≤ (m : ℤ)-7 by omega) (show 0 ≤ G.sqE u by omega)
  have qs : G.red u^2 ≤ 4*G.red u := by nlinarith
  by_cases q : G.red u ≤ 1
  · have cg : ∑ j, (1-G.A u j)*G.inside u j = G.cut u := by
      simp only [sub_mul,one_mul,sum_sub_distrib,cut,mul_sub]
      have g : ∑ j, G.inside u j = ∑ j, G.A u j * G.w j := by
        unfold inside
        rw [sum_comm]
        simp only [← mul_sum,w]
      rw [g]
    have pt (j) : G.E u j * G.spread u j ≤
        G.E u j - G.A u j * G.E u j + (1-G.A u j)*G.inside u j := by
      by_cases hj : j = u
      · subst j; simp [G.ed,G.loopless,g0]
      have l := comm j hj
      have h := (bounds j).2.2 hj
      have := g0 j
      have := G.E_nonneg u j
      have := (bounds j).1
      have := f0 j
      rcases G.zero_one u j with a|a <;> rw [a] at h l ⊢ <;> interval_cases G.E u j <;> linarith
    have e := sum_le_sum (s := univ) fun j _ => pt j
    rw [sum_add_distrib,sum_sub_distrib,cg] at e
    change _ ≤ G.w u - G.red u + _ at e
    linarith only [lower,upper,ml,qs,q,cn,e,wu,sq8]
  have pt (j) : G.E u j * G.spread u j ≤ G.E u j - G.A u j * G.E u j := by
    have := G.E_nonneg u j
    by_cases z : G.E u j = 0
    · simp [z]
    rcases G.zero_one u j with a|a
    · have h : G.spread u j + G.red u + G.E u j ≤ G.w u := by
        rw [spread,red,w,← (sum_ite_eq' univ j (G.E u)).trans (if_pos (mem_univ _))]
        rw [← sum_add_distrib,← sum_add_distrib]
        apply sum_le_sum
        intro k _
        by_cases he : k = j
        · subst k; simp [G.loopless,a]
        rw [if_neg he]
        rcases G.zero_one u k with b|b
        · rw [b]; rcases G.zero_one k j with c|c <;> rw [c] <;> linarith [G.E_nonneg u k]
        by_cases e : G.E u k = 0
        · simp [e]
        have v := (bounds k).2.1 (by have := G.E_nonneg u k; omega) (.inl b)
        have r := single_le_sum (s := univ) (f := fun l => G.E u l * G.A l k)
          (fun l _ => mul_nonneg (G.E_nonneg u l) (G.a0 l k)) (mem_univ j)
        change _ ≤ G.spread u k at r
        rw [v,G.symm j k] at r
        have nz : G.A k j = 0 := by
          rcases G.zero_one k j with c|c
          · exact c
          · rw [c] at r; omega
        rw [nz,b]; linarith
      rw [a]
      nlinarith [show G.spread u j ≤ 1 by omega]
    rw [(bounds j).2.1 (by omega) (.inl a),a]; ring_nf; exact le_rfl
  have e := sum_le_sum (s := univ) fun j _ => pt j
  rw [sum_sub_distrib] at e
  change _ ≤ G.w u - G.red u at e
  linarith only [lower,upper,ml,qs,e,wu,sq,q4]

private lemma totalPair (i : V) : 2*G.w i ≤ G.W := by
  have h (j : V) : G.E i j + (if i = j then G.w i else 0) ≤ G.w j := by
    by_cases ne : i = j
    · subst j; simp [G.ed]
    rw [if_neg ne,add_zero,G.E_symm]
    exact single_le_sum (f := G.E j) (fun k _ => G.E_nonneg j k) (mem_univ i)
  have he := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ i)] at he
  rw [two_mul]
  exact he

private lemma deficitTwo (i : V) (hi : G.x p i = -2) :
    (m : ℤ)+1+G.Q p+G.T p ≤ G.sqE i := by
  have h := G.cutEq i
  rw [hi] at h
  linarith only [h,(G.cutBounds i).1]

-- Two estimates of the deficit supported on vertices of offset below -2.
private lemma minusFour (ub : m ≤ 15) (i : V) (hi : G.x p i = -4)
    (lo : ∀ j, -4 ≤ G.x p j) (up : ∀ j, G.x p j ≤ 0) :
    6*(-G.R p i - 2*G.w i) ≤ 14*(G.Q p + G.T p - 12) ∧
    -G.R p i - 2*G.w i ≤ 2*(G.W + G.Q p + 3*G.T p - G.w i - 4) ∧
    G.Q p + G.T p - (G.U p i + G.S p i) ≤ -3*(G.T p - G.S p i) := by
  have qt := G.off i
  rw [hi] at qt
  have cost (j : V) : 0 ≤ G.w j + G.x p j ^ 2 + 3*G.x p j := by
    have := lo j
    have := up j
    have ew := G.evenW j
    have wn := G.w_nonneg j
    by_cases wz : G.w j = 0
    · have h0 : G.sqE j = 0 := sum_eq_zero fun k hk => by
        rw [row0 (f := G.E j) (fun a _ => G.E_nonneg j a) wz hk]; decide
      have c := G.cutEq j
      have d := (G.cutBounds j).1
      have r : G.red j = 0 := sum_eq_zero fun k hk => by
        rw [row0 (f := G.E j) (fun a _ => G.E_nonneg j a) wz hk,mul_zero]
      interval_cases G.x p j <;> linarith
    interval_cases G.x p j <;> norm_num <;> omega
  have pt (j : V) :
      6*(-(G.E i j * G.x p j) - 2*G.E i j) ≤
        14*(G.x p j ^ 2 + G.x p j - if i = j then 12 else 0) ∧
      -(G.E i j * G.x p j) - 2*G.E i j ≤
        2*(G.w j + G.x p j ^ 2 + 3*G.x p j - (if i = j then G.w i + 4 else 0)) ∧
      G.x p j ^ 2 + G.x p j - (G.A i j * G.x p j ^ 2 + G.A i j * G.x p j) ≤
        -3*(G.x p j - G.A i j * G.x p j) := by
    by_cases ne : i = j
    · subst j; simp only [hi,G.ed,G.loopless,if_true]; exact ⟨by decide,by linarith,by decide⟩
    simp only [if_neg ne]
    have ej : G.E i j ≤ G.w j := by
      rw [G.E_symm]
      exact single_le_sum (f := G.E j) (fun k _ => G.E_nonneg j k) (mem_univ i)
    have cap (hj : G.x p j ≤ -3) : G.E i j ≤ 14 := by
      have a := G.A2_eq p i j
      rw [(G.params).1,(G.params).2.1,if_neg ne,hi] at a
      have b : 0 ≤ G.A2 i j := sum_nonneg fun k _ => mul_nonneg (G.a0 i k) (G.a0 k j)
      rcases G.zero_one i j with u|u <;> rw [u] at a <;> linarith
    have l := lo j
    have u := up j
    have e := G.E_nonneg i j
    have c := cost j
    refine ⟨?_,?_,?_⟩
    · by_cases h : G.x p j ≤ -3
      · have := cap h; interval_cases G.x p j <;> linarith
      interval_cases G.x p j <;> linarith
    · interval_cases G.x p j <;> linarith
    · rcases G.zero_one i j with b|b <;> rw [b] <;> interval_cases G.x p j <;> decide
  have a := sum_le_sum (s := univ) fun j _ => (pt j).1
  have b := sum_le_sum (s := univ) fun j _ => (pt j).2.1
  have c := sum_le_sum (s := univ) fun j _ => (pt j).2.2
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,sum_ite_eq,
    mem_univ,if_true] at a b c
  unfold R Q T U S W
  change _ ≤ _ ∧ -_ - 2*(∑ j, G.E i j) ≤ _ ∧ _
  exact ⟨a,by linarith only [b],c⟩

private lemma minOffset (ub : m ≤ 15) (mx : ∀ j, G.x p j ≤ 0) (v : V) : -3 ≤ G.x p v := by
  obtain ⟨i,_,mi⟩ := exists_min_image univ (G.x p) ⟨v,mem_univ _⟩
  apply le_trans _ (mi v (mem_univ _))
  by_contra! h
  obtain ⟨nq,qi,_⟩ := G.offsetBounds i
  have lo : -8 ≤ G.x p i := by by_contra! e; nlinarith [show G.x p i ≤ -9 by omega]
  have hw : G.w i + (∑ j, G.A i j * G.w j) ≤ G.W := by
    have a (j) : (if i = j then G.w i else 0) + G.A i j * G.w j ≤ G.w j := by
      by_cases e : i = j
      · subst j; simp [G.loopless]
      rcases G.zero_one i j with b|b <;> simp [e,b,G.w_nonneg]
    simpa only [W,sum_add_distrib,sum_ite_eq,mem_univ,if_true] using
      sum_le_sum (s := univ) (fun j _ => a j)
  have hs : G.T p - G.x p i ≤ G.S p i := by
    have a (j) : G.x p j - (if i = j then G.x p i else 0) ≤ G.A i j * G.x p j := by
      by_cases e : i = j
      · subst j; simp [G.loopless]
      rcases G.zero_one i j with b|b <;> simp [e,b,mx j]
    simpa only [T,S,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] using
      sum_le_sum (s := univ) (fun j _ => a j)
  have us : 0 ≤ G.U p i + G.S p i := by
    rw [U,S,← sum_add_distrib]
    exact sum_nonneg fun j _ => by rw [← mul_add]; exact mul_nonneg (G.a0 i j) (convex _)
  have r : G.x p i * G.w i ≤ G.R p i := by
    rw [w,mul_sum]
    exact sum_le_sum fun j _ => by
      rw [mul_comm (G.x p i)]
      exact mul_le_mul_of_nonneg_left (mi j (mem_univ _)) (G.E_nonneg i j)
  have qt := G.off i
  have w := G.rowW i
  have a := G.aw i
  have wn := G.w_nonneg i
  have tw := G.totalPair i
  have wt := G.totalW
  by_cases four : G.x p i = -4
  · obtain ⟨e,f,g⟩ := G.minusFour ub i four (fun j => four ▸ mi j (mem_univ _)) mx
    rw [four] at qt w a hs r
    linarith only [ub,nq,hw,hs,us,r,qt,w,a,wn,tw,wt,e,f,g]
  have : G.x p i ≤ -5 := by omega
  interval_cases G.x p i <;> linarith only [ub,nq,hw,hs,us,r,qt,w,a,wn,tw,wt]

private theorem red_parity (G : BookGraph N m n) (z : Fin N) :
    Even (G.deg z * (m - 1 : ℤ) - ∑ v, G.A z v * G.E z v) := by
  unfold deg
  rw [sum_mul, ← sum_sub_distrib]
  have h (v) : G.A z v * (m - 1 : ℤ) - G.A z v * G.E z v =
      ∑ w, G.A z v * (G.A z w * G.A w v) := by
    rw [← mul_sum]
    rcases G.zero_one z v with hv | hv
    · simp [hv]
    have hn : z ≠ v := by
      rintro rfl
      simp [G.loopless] at hv
    simp [E, hv, hn, A2]
  simp_rw [h]
  apply even_sym
  · intro i j
    rw [G.symm j i]; ring
  · intro i
    simp [G.loopless]

-- For odd m both colors have even total deficit at each vertex.
theorem gap6_odd_deficit_parity (hm : Odd m) (i : V) :
    G.w i % 2 = 0 ∧ (∑ j, G.A i j * G.E i j) % 2 = 0 ∧
      (∑ j, (1-G.A i j) * G.E i j) % 2 = 0 := by
  have he := Int.even_iff.mp (red_parity G i)
  have ho := Int.odd_iff.mp ((Int.odd_coe_nat m).mpr hm)
  have ht := Int.even_iff.mp ((show Even ((m : ℤ)-1) from Int.even_iff.mpr (by omega)).mul_left
    (G.deg i))
  have hw := G.evenW i
  simp only [sub_mul,one_mul,sum_sub_distrib]
  unfold w at *
  omega

theorem gap6_neighborhood_cut (i : V) :
    let a := G.x p i
    let r := ∑ j, G.A i j * G.E i j
    let c := ∑ j, G.A i j * (G.w j - ∑ k, G.A i k * G.E k j)
    r ≤ c ∧ 2*c + 2*(G.w i-r) ≤ G.W ∧
      4*c = vN*(a^2+4*a+3) - 4*(G.Q p + G.T p) + 4*(∑ j, G.E i j^2) +
        (8*a+20)*r + 3*a^2 - (4*a+8)*G.w i - 3 :=
  ⟨(G.cutBounds i).1,(G.cutBounds i).2,G.cutEq i⟩

private lemma lowPositive (z : ∃ j, G.x p j = 0) (i : V) (hi : G.x p i = -1) :
    2 ≤ G.w i := by
  by_contra! h
  have wi : G.w i = 0 := by have := G.evenW i; have := G.w_nonneg i; omega
  have ei (j) : G.E i j = 0 := row0 (f := G.E i) (fun k _ => G.E_nonneg i k) wi (mem_univ j)
  have hb := (G.cutBounds i).1
  have c := G.cutEq i
  rw [hi,wi] at c
  simp only [red,sqE,ei,mul_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at c hb
  have qt : G.Q p + G.T p = 0 := by
    have a := G.off i
    rw [hi] at a
    linarith
  have two (j) : G.x p j = -1 ∨ G.x p j = 0 := by
    have a := G.off j
    rw [qt] at a
    by_contra! b
    rcases show G.x p j ≤ -2 ∨ 1 ≤ G.x p j by omega with e|e <;> nlinarith
  have bound (u j : V) (hu : G.x p u = -1) (wu : G.w u = 0) (hj : G.x p j = 0) :
      2 + 2*G.A u j ≤ G.w j := by
    have f (k) : G.E u k = 0 := row0 (f := G.E u) (fun l _ => G.E_nonneg u l) wu (mem_univ k)
    have ne : u ≠ j := by rintro rfl; omega
    have a := G.commutator_eq p u j
    rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,hu,hj,if_neg ne] at a
    simp only [f,zero_mul,sub_zero] at a
    have lo : 0 ≤ G.inside u j := sum_nonneg fun k _ => mul_nonneg (G.a0 u k) (G.E_nonneg k j)
    have up : G.inside u j ≤ G.w j := sum_le_sum fun k _ => by
      rw [G.E_symm j k]; rcases G.zero_one u k with b|b <;> simp [b,G.E_nonneg]
    unfold inside at lo up
    have b := G.rowW u
    have d := G.rowW j
    rw [wu,hu] at b
    rw [hj] at d
    rcases G.zero_one u j with e|e <;> rw [e] at a ⊢ <;> linarith
  let f := fun j => 2 + 2*G.x p j + 2*G.A i j + 2*(G.A i j * G.x p j)
  have pt (j) (_ : j ∈ univ) : f j ≤ G.w j := by
    rcases two j with b|b
    · simp [f,b,G.w_nonneg]
    simpa [f,b] using bound i j hi wi b
  have si := G.rowW i
  rw [hi,wi] at si
  have st : G.W ≤ ∑ j, f j := by
    simp only [f,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change G.W ≤ ↑(4*m+13)*2 + 2*G.T p + 2*G.deg i + 2*G.S p i
    rw [G.dx,hi]
    push_cast
    linarith [G.totalW]
  have eq (j) := eqrow pt st (mem_univ j)
  have all0 (j) (hj : G.x p j = -1) : G.w j = 0 := by rw [← eq j]; simp [f,hj]
  have lo (j) (_ : j ∈ univ) : 4 + 4*G.x p j ≤ G.w j := by
    rcases two j with e|e
    · rw [e]; linarith [G.w_nonneg j]
    rw [e]
    by_contra! a
    have sj : G.S p j = 0 := by
      apply sum_eq_zero
      intro k _
      rcases two k with b|b
      · have d := bound k j b (all0 k b) e
        rw [G.symm j k,show G.A k j = 0 by have := G.zero_one k j; omega,zero_mul]
      rw [b,mul_zero]
    have s := G.rowW j
    rw [sj,e] at s
    have nonpos : G.S p i ≤ 0 := sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (G.a0 i k) (by have := two k; omega)
    linarith only [s,si,nonpos,bound i j hi wi e,G.a0 i j]
  have t := sum_le_sum lo
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at t
  change ↑(4*m+13)*4 + 4*G.T p ≤ G.W at t
  push_cast at t
  obtain ⟨j,hj⟩ := z
  have ww : G.w j ≤ G.W := single_le_sum (f := G.w) (fun k _ => G.w_nonneg k) (mem_univ j)
  linarith only [t,ww,G.totalW,qt,bound i j hi wi hj,G.a0 i j]

theorem gap6_odd_reduction (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15) :
    (∀ i, -3 ≤ G.x p i ∧ G.x p i ≤ 0) ∧ (∃ i, G.x p i = 0) ∧
    G.T p % 2 = 1 ∧ G.T p ≤ -3 ∧
    (∀ i, G.x p i = -1 → 2 ≤ G.w i) ∧
    (∀ i, G.x p i = -2 → (m : ℤ)+1+G.Q p+G.T p ≤ ∑ j, G.E i j^2) := by
  have ub : m ≤ 15 := by omega
  have mx (j) : G.x p j ≤ 0 := by
    by_contra! h
    exact G.nonregular size 1 (.inr rfl) (G.highRegular ub j (by omega))
  have z : ∃ i, G.x p i = 0 := by
    by_contra! h
    have x1 (i) : G.x p i ≤ -1 := by have := h i; have := mx i; omega
    have q1 (i) (_ : i ∈ univ) : (1 : ℤ) ≤ G.x p i ^ 2 := by nlinarith [x1 i]
    have tot : G.Q p ≤ ∑ _ : V, (1 : ℤ) := by
      simpa using (G.offsetBounds (0 : V)).1
    apply G.nonregular size (-1) (.inl rfl)
    intro i
    have e := eqrow q1 tot (mem_univ i)
    nlinarith [x1 i]
  refine ⟨fun i => ⟨G.minOffset ub mx i,mx i⟩,z,G.oddT,?_,G.lowPositive z,G.deficitTwo⟩
  have t : G.T p ≤ 0 := sum_nonpos fun j _ => mx j
  have o := G.oddT
  by_contra! b
  have ht : G.T p = -1 := by omega
  obtain ⟨i,hi⟩ : ∃ i, G.x p i ≠ 0 := by
    by_contra! a
    simp [T,a] at ht
  have f (j : V) (_ : j ∈ univ) : G.x p j ≤ if i = j then (-1 : ℤ) else 0 := by
    split
    · subst j; have := mx i; omega
    exact mx j
  have tot : (∑ j, if i = j then (-1 : ℤ) else 0) ≤ G.T p := by simp [ht]
  have e (j) := eqrow f tot (mem_univ j)
  exact G.singleton (by omega) i (by simpa using e i) fun j ne => by simpa [Ne.symm ne] using e j

theorem gap6_odd_regular_impossible (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15)
    (reg : ∀ i j, G.deg i = G.deg j) : False := by
  obtain ⟨_,⟨i,hi⟩,_,ht,_⟩ := G.gap6_odd_reduction size
  have eq (j) : G.x p j = 0 := by rw [x,reg j i]; exact hi
  simp [T,eq] at ht

-- With two degrees and no zero deficit, evenness gives a floor of two.
-- At a vertex of least deficit among the low vertices, the total deficit
-- of the nonneighbors then bounds the number of low nonneighbors by two.
theorem gap6_odd_two_degrees (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15)
    (range : ∀ i, G.x p i = -1 ∨ G.x p i = 0)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    G.T p ^ 2 ≤ vN ∧ ∀ i, G.x p i = -1 → -G.T p - 1 ≤ G.w i := by
  obtain ⟨_,_,_,tn,pos,_⟩ := G.gap6_odd_reduction size
  have sq (j) : G.x p j ^ 2 = -G.x p j := by rcases range j with e|e <;> rw [e] <;> decide
  have qt : G.Q p = -G.T p := by simp only [Q,sq,sum_neg_distrib,T]
  have z (j) (hj : G.x p j = 0) : 2 ≤ G.w j := by
    have := floor j hj
    have := G.evenW j
    have := G.w_nonneg j
    omega
  have low : (univ.filter fun j => G.x p j = -1).Nonempty := by
    by_contra h
    have e (j) : G.x p j = 0 := (range j).resolve_left fun b =>
      h ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩⟩
    simp [T,e] at tn
  obtain ⟨i,hi,mi⟩ := exists_min_image _ G.w low
  have xi := (mem_filter.mp hi).2
  have wi := pos i xi
  have lower (j) : 2 - (G.w i-2)*G.x p j ≤ G.w j := by
    rcases range j with e|e
    · have h := mi j (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [e]; linarith
    rw [e]; linarith [z j e]
  have pt (j) (_ : j ∈ univ) : 2 - (G.w i-2)*G.x p j - 2*G.A i j +
      (G.w i-2)*(G.A i j * G.x p j) ≤ G.w j - G.A i j * G.w j := by
    rcases G.zero_one i j with b|b <;> rw [b] <;> linarith only [lower j]
  have miss := sum_le_sum pt
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at miss
  change ↑(4*m+13)*2 - (G.w i-2)*G.T p - 2*G.deg i + (G.w i-2)*G.S p i ≤
    G.W - ∑ j, G.A i j*G.w j at miss
  rw [G.dx,xi,G.totalW,qt] at miss
  push_cast at miss
  have awi := G.aw i
  have sw := G.rowW i
  have us : G.U p i = -G.S p i := by simp only [U,S,sq,mul_neg,sum_neg_distrib]
  rw [xi,qt,us] at awi
  rw [xi] at sw
  have r : -G.w i ≤ G.R p i := by
    rw [w,← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rcases range j with e|e <;> rw [e] <;> linarith [G.E_nonneg i j]
  have ix : -G.T p - 1 ≤ G.w i := by
    by_contra! h
    linarith only [miss,awi,sw,r,congrArg (G.w i * ·) sw,
      mul_pos (show 0 < G.w i by omega) (sub_pos.mpr h)]
  have bx (j) (hj : G.x p j = -1) : -G.T p - 1 ≤ G.w j :=
    ix.trans (mi j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  refine ⟨?_,bx⟩
  have lb (j) (_ : j ∈ univ) : 2 + (G.T p+3)*G.x p j ≤ G.w j := by
    rcases range j with e|e
    · rw [e]; linarith [bx j e]
    rw [e]; linarith [z j e]
  have sum := sum_le_sum lb
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  change ↑(4*m+13)*2 + (G.T p+3)*G.T p ≤ G.W at sum
  rw [G.totalW,qt] at sum
  push_cast at sum
  linarith only [sum]

#print axioms gap6_odd_deficit_parity
#print axioms gap6_neighborhood_cut
#print axioms gap6_odd_reduction
#print axioms gap6_odd_regular_impossible
#print axioms gap6_odd_two_degrees

end UniversalCompass.BookGraph
