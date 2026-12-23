import UniversalRamsey
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform degree bounds for book graphs with gap six

The offset of a vertex is its degree minus `2m + 5`. The neighbourhood
identity controls positive offsets by the global second moment. At equality,
the deficit across the neighbourhood forces regularity.
-/

open Finset
namespace UniversalCompass.BookGraph

variable {N m n : ℕ}

private def inside (G : BookGraph N m n) (i : Fin N) :=
  ∑ j, G.A i j * ∑ k, G.A i k * G.E k j

private def defectSq (G : BookGraph N m n) (p : ℤ) (i : Fin N) :=
  ∑ j, (G.E i j - G.x p j)^2

private def incident (G : BookGraph N m n) (i : Fin N) :=
  ∑ j, G.A i j * G.E i j

private lemma inside_nn (G : BookGraph N m n) (i : Fin N) : 0 ≤ G.inside i := by
  have nn (j) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
  exact sum_nonneg fun j _ => mul_nonneg (nn j)
    (sum_nonneg fun k _ => mul_nonneg (nn k) (G.E_nonneg k j))

-- Sum the commutator on the red neighbours, then complete a square in each column.
private lemma neighbourhood (G : BookGraph N m n) (p : ℤ) (i : Fin N) :
    let t := G.x p i
    let c := (m : ℤ) - G.hC p
    G.inside i + G.defectSq p i + (G.aC p + 2*t)*G.incident i =
      (G.bC p + t)*(G.w i - G.T p) + (p + 2*t - c + G.aC p)*G.S p i -
      (G.hC p - t)*t + G.U p i + c*(p+t)*t := by
  intro t c
  have pt (j) :
      G.A i j * (∑ k, (G.A i k * G.E k j - G.E i k * G.A k j)) +
        G.E i j * G.A2 i j + (G.E i j - G.x p j)^2 +
        (G.aC p + 2*t)*(G.A i j * G.E i j) =
      (G.bC p + t)*G.E i j + G.x p j^2 - G.E i j * G.x p j +
        (G.S p i + c*t)*G.A i j - G.A i j * G.S p j - c*(G.A i j * G.x p j) := by
    rw [G.commutator_eq p]
    by_cases h : i = j
    · subst j
      simp [E, G.loopless]
    rw [G.A2_eq p, if_neg h]
    unfold t c aC
    rcases G.zero_one i j with e|e <;> rw [e] <;> ring
  have swap : (∑ j, G.A i j * ∑ k, G.E i k * G.A k j) = ∑ j, G.E i j * G.A2 i j := by
    simp only [A2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [G.symm j k]
    ring
  have e := sum_congr (s₁ := univ) rfl (fun j _ => pt j)
  simp only [sum_sub_distrib, mul_sub (G.A i _), sum_add_distrib, ← mul_sum, swap,
    G.A2x_identity p] at e
  have d : G.deg i = p + t := by unfold t x; ring
  unfold inside defectSq incident
  unfold t c at *
  unfold deg w T Q R S at *
  linear_combination e + ((∑ j, G.A i j * G.x p j) + ((m : ℤ) - G.hC p)*G.x p i)*d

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

private lemma convex (a : ℤ) : 0 ≤ a^2 + a := by
  rcases show a ≤ -1 ∨ 0 ≤ a by omega with e|e <;> nlinarith

private lemma moments : G.T p ≤ G.Q p ∧ G.Q p ≤ vN := by
  have nw : 0 ≤ G.W := sum_nonneg fun j _ => G.w_nonneg j
  exact ⟨sum_le_sum fun j _ => by linarith [convex (-G.x p j)], by linarith [G.totalW]⟩

private lemma incident_nn (i : V) : 0 ≤ G.incident i :=
  sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (G.E_nonneg i j)

private lemma neighbourhood_eq (i : V) :
    let t := G.x p i
    2 * (G.inside i + G.defectSq p i + (5 + 2*t)*G.incident i) =
      3 * (G.T p - G.w i) + 2 * G.U p i -
        (2*(m : ℤ) + 11 + 2*t)*(t^2 + 3*t - 3) - (6*(m : ℤ) + 12)*t := by
  dsimp only
  obtain ⟨hb, ha, hh, _, _⟩ := G.params
  have e := G.neighbourhood p i
  dsimp only at e
  rw [hb, ha, hh] at e
  linear_combination 2 * e + (2*(m : ℤ) + 11 + 2*G.x p i) * G.rowW i

/-- Above offset one, both discarded neighbourhood terms are nonnegative. -/
theorem gap6_neighborhood_bound (i : V) (ht : 2 ≤ G.x p i) :
    let t := G.x p i
    2 * (∑ j, (G.E i j - G.x p j)^2) ≤
      3 * (G.T p - G.w i) + 2 * G.U p i -
        (2*(m : ℤ) + 11 + 2*t)*(t^2 + 3*t - 3) - (6*(m : ℤ) + 12)*t := by
  dsimp only
  rw [← G.neighbourhood_eq i]
  change 2 * G.defectSq p i ≤ _
  linarith only [G.inside_nn i, mul_nonneg (by omega : 0 ≤ 5 + 2 * G.x p i) (G.incident_nn i)]

/-- The maximum degree is at most `2m + 6`, for both parities of `m`. -/
theorem gap6_uniform_max_offset_le_one (hm : 5 ≤ m) (i : V) : G.x p i ≤ 1 := by
  by_contra! h
  have ht : 2 ≤ G.x p i := by omega
  have hu : G.U p i ≤ G.Q p := by
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with e|e <;> simp [e, sq_nonneg]
  have nn : 0 ≤ 2 * (∑ j, (G.E i j - G.x p j)^2) :=
    mul_nonneg (by decide) (sum_nonneg fun _ _ => sq_nonneg _)
  have f : 7 ≤ G.x p i ^ 2 + 3 * G.x p i - 3 := by nlinarith
  have g := mul_le_mul (by omega : 2*(m : ℤ) + 15 ≤ 2*m + 11 + 2*G.x p i)
    f (by decide) (by omega)
  have k := mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ 6*(m : ℤ) + 12)
  linarith only [hm, G.gap6_neighborhood_bound i ht, nn, g, k, hu, G.w_nonneg i,
    G.moments.1, G.moments.2]

private lemma highSum (i : V) (hi : G.x p i = 1) (mx : ∀ j, G.x p j ≤ 1) :
    2 * (∑ j, G.A i j * G.w j) ≤ 2*vN - 2*G.Q p - 6*G.w i := by
  have hr : G.R p i ≤ G.w i := by
    apply sum_le_sum
    intro j _
    simpa using mul_le_mul_of_nonneg_left (mx j) (G.E_nonneg i j)
  have hu : G.U p i - G.S p i ≤ G.Q p - G.T p := by
    unfold U S Q T
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a
    · rw [a]; linarith [convex (-G.x p j)]
    · simp [a]
  have a := G.aw i
  have w := G.rowW i
  rw [hi] at a w
  linarith only [a, w, hr, hu]

private def sqE (i : V) := ∑ j, G.E i j ^ 2
private def cut (i : V) := ∑ j, G.A i j * (G.w j - ∑ k, G.A i k * G.E k j)

-- The deficit across the red neighborhood counts each crossing pair once.
private lemma cutBounds (i : V) :
    G.incident i ≤ G.cut i ∧ 2 * G.cut i + 2 * (G.w i - G.incident i) ≤ G.W := by
  let f := fun j k => G.A i j * (1 - G.A i k) * G.E j k
  have hc : G.cut i = ∑ j, ∑ k, f j k := by
    unfold cut w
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
  have hb : G.w i - G.incident i = ∑ j, ∑ k, b j k := by simp [b,w,incident,sum_sub_distrib]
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

-- Express the cut as the total deficit of the neighbours minus the internal deficit.
private lemma gap6_neighborhood_cut (i : V) :
    4 * G.cut i = vN * (G.x p i ^ 2 + 4*G.x p i + 3) - 4*(G.Q p + G.T p) +
      4*G.sqE i + (8*G.x p i+20)*G.incident i + 3*G.x p i ^ 2 -
      (4*G.x p i+8)*G.w i - 3 := by
  have e : G.defectSq p i = G.sqE i - 2*G.R p i + G.Q p := by
    unfold defectSq sqE R Q
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have c : G.cut i = (∑ j, G.A i j * G.w j) - G.inside i := by
    simp only [cut, inside, mul_sub, sum_sub_distrib]
  rw [c]
  have h := G.neighbourhood_eq i
  dsimp only at h
  rw [e] at h
  linear_combination 2 * G.aw i - 2 * h

private lemma cost (i : V) : G.w i ≤ G.sqE i := by
  apply sum_le_sum
  intro j _
  linarith [convex (-G.E i j)]


/-- A single vertex of offset one forces equality in the global moment bound. -/
theorem gap6_offset_one_forces_regular (hm : 5 ≤ m) (i : V) (hi : G.x p i = 1) :
    G.w i = 0 ∧ G.Q p = vN ∧ G.T p = vN ∧ ∀ j, G.deg j = 2*(m : ℤ) + 6 := by
  have mx := G.gap6_uniform_max_offset_le_one hm
  have hs := G.highSum i hi mx
  have nn := sum_nonneg (s := univ) (fun j _ => mul_nonneg (G.a0 i j) (G.w_nonneg j))
  have cr := (G.cutBounds i).2
  rw [G.totalW] at cr
  have ce := G.gap6_neighborhood_cut i
  rw [hi] at ce
  have eq : G.w i = 0 ∧ G.Q p = vN ∧ G.T p = vN := by
    obtain ⟨tq, qn⟩ := G.moments
    have rr := G.incident_nn i
    have we := G.cost i
    have wn := G.w_nonneg i
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨eq.1, eq.2.1, eq.2.2, fun j => ?_⟩
  have t : ∑ _ : V, (1 : ℤ) ≤ G.T p := by simp [eq.2.2]
  have e := eqrow (f := G.x p) (g := fun _ => 1) (fun k _ => mx k) t (mem_univ j)
  rw [G.dx, e]
  ring

theorem gap6_irregular_offset_nonpos (hm : 5 ≤ m)
    (irr : ¬ ∀ i j, G.deg i = G.deg j) (i : V) : G.x p i ≤ 0 := by
  by_contra! h
  have hi : G.x p i = 1 := by have := G.gap6_uniform_max_offset_le_one hm i; omega
  have reg := (G.gap6_offset_one_forces_regular hm i hi).2.2.2
  exact irr fun j k => (reg j).trans (reg k).symm

/-! ## Regular graphs and restricted eigenvalue multiplicities -/

private lemma regularOffsets (reg : ∀ i j, G.deg i = G.deg j) :
    (∀ i, G.x p i = -1) ∨ (∀ i, G.x p i = 1) := by
  let r := G.x p (0 : V)
  have he (i) : G.x p i = r := by unfold r x; rw [reg i 0]
  have hq : G.Q p = vN * r^2 := by simp [Q, he]
  have r2 : r^2 ≤ 1 := by
    have le := G.moments.2
    rw [hq] at le
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using le) (by positivity : 0 < vN)
  have nz : r ≠ 0 := by
    intro h
    have t := G.oddT
    simp [T, he, h] at t
  rcases show r = -1 ∨ r = 1 by
    have : -1 ≤ r := by nlinarith
    have : r ≤ 1 := by nlinarith
    omega with h|h
  · exact .inl fun i => (he i).trans h
  · exact .inr fun i => (he i).trans h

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

private lemma spectral_eq (r : ℤ) (hr : r = -1 ∨ r = 1)
    (reg : ∀ i, G.x p i = r) :
    ∃ z : ℤ, z^2 * ((5+2*r)^2 + 4*((m : ℤ)+1-r)) = ((vN-1)*(5+2*r)-2*(p+r))^2 := by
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
    rcases hr with e|e <;> rw [e] <;> push_cast <;> constructor
    all_goals first | ring1 | linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨k,hk⟩ := multiplicity (fun i j => (G.A i j : ℝ)) d a u (by positivity)
    num.1 (by simp [G.loopless]) (by intros i j; rw [G.symm]) row sq num.2
  have z : (2*(k : ℤ)-(vN-1))^2 * (a^2+4*(d-u)) = ((vN-1)*a-2*d)^2 := by
    push_cast at hk
    exact_mod_cast hk
  unfold d u a at z
  refine ⟨2*(k : ℤ)-(vN-1), ?_⟩
  linear_combination z

-- Cancelling the multiplicity factor in the integers proves integrality of
-- the square root. It divides the trace numerator and hence its constant term.
private lemma trace_divisor {D c : ℕ} {a z : ℤ}
    (h : z^2 * (D : ℤ) = (a*D - c)^2) (hn : a*(D : ℤ) - c ≠ 0) :
    ∃ s : ℕ, s^2 = D ∧ s ∣ c := by
  have nz : z ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    exact (pow_ne_zero 2 hn) h.symm
  obtain ⟨s, hs⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨(D : ℤ), h.symm⟩
  have sq : s^2 = (D : ℤ) := by
    rw [hs, mul_pow] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 nz) h.symm
  have dvd : s ∣ (c : ℤ) := by
    refine ⟨a*s-z, ?_⟩
    linear_combination -hs - a * sq
  refine ⟨s.natAbs, ?_, ?_⟩
  · simpa using congrArg Int.natAbs sq
  · simpa using Int.natAbs_dvd_natAbs.mpr dvd

/-- The two possible degrees and their corresponding integer discriminant roots. -/
theorem gap6_regular_divisibility (reg : ∀ i j, G.deg i = G.deg j) :
    ((∀ i, G.deg i = 2*(m : ℤ) + 4) ∧ ∃ s : ℕ, s^2 = 4*m + 17 ∧ s ∣ 6) ∨
    ((∀ i, G.deg i = 2*(m : ℤ) + 6) ∧ ∃ s : ℕ, s^2 = 4*m + 49 ∧ s ∣ 222) := by
  rcases G.regularOffsets reg with lo|hi
  · obtain ⟨z,hz⟩ := G.spectral_eq (-1) (.inl rfl) lo
    refine .inl ⟨fun i => by rw [G.dx, lo]; ring, trace_divisor (a := 2) (z := z) ?_ (by omega)⟩
    push_cast
    linear_combination hz
  · obtain ⟨z,hz⟩ := G.spectral_eq 1 (.inr rfl) hi
    refine .inr ⟨fun i => by rw [G.dx, hi]; ring, trace_divisor (a := 6) (z := z) ?_ (by omega)⟩
    push_cast
    linear_combination hz

private lemma odd_divisor_222 (s : ℕ) (hd : s ∣ 222) (ho : s^2 % 4 = 1) :
    s = 1 ∨ s = 3 ∨ s = 37 ∨ s = 111 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (show s ∣ 2 * (3 * 37) from hd)
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hb
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp ha with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hu with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp hv with rfl|rfl <;> norm_num at *

/-- The only possible regular parameters above four are 330 and 3068. -/
theorem gap6_regular_impossible_all_m (hm : 5 ≤ m) (h330 : m ≠ 330) (h3068 : m ≠ 3068)
    (reg : ∀ i j, G.deg i = G.deg j) : False := by
  rcases G.gap6_regular_divisibility reg with ⟨_, s, hs, hd⟩|⟨_, s, hs, hd⟩
  · have := Nat.le_of_dvd (by decide) hd
    nlinarith
  · rcases odd_divisor_222 s hd (by omega) with h|h|h|h <;> rw [h] at hs <;> omega

end UniversalCompass.BookGraph
