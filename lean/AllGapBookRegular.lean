import UniversalRamsey
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Regular book graphs at order 4m + 2d + 1

The corner of the bordered square gives `S - 4*r = N + q₀^2`. Thus the cubic
trace bounds apply to every feasible degree offset. Counting even squares in
the resulting fixed-width windows gives density one. When the deficit is zero,
the exact trace gives an additional divisibility condition.
-/

open UniversalCompass Finset Matrix Filter Topology

set_option maxHeartbeats 1200000

namespace AllGapReg

def r (d : ℕ) (c : ℤ) := (1-c) * ((d : ℤ)-3+3*c)
def a (d : ℕ) (c : ℤ) := (d : ℤ)+2*c-2
def q₀ (d : ℕ) (c : ℤ) := 4-(d : ℤ)-4*c
def S (d : ℕ) (c : ℤ) (m : ℕ) := (↑(4*m+2*d+1) : ℤ) + a d c ^ 2

theorem corner (d : ℕ) (c : ℤ) : a d c ^ 2 - 4*r d c = q₀ d c ^ 2 := by
  unfold a r q₀
  ring

theorem offset_bounds {d : ℕ} {c : ℤ} (hd : 1 ≤ d) (hr : 0 ≤ r d c) :
    3 - (d : ℤ) ≤ 3*c ∧ -(d : ℤ) ≤ c ∧ c ≤ 1 ∧ 1 ≤ a d c := by
  unfold r at hr
  unfold a
  rcases mul_nonneg_iff.mp hr with h | h <;> omega

section Graph
variable {N m n : ℕ} (G : BookGraph N m n)

private theorem degree_even (hN : Odd N) {p : ℤ} (hp : ∀ i, G.deg i = p) : Even p := by
  let f (i j : Fin N) := if i < j then G.A i j else 0
  have he (i j) : G.A i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, not_lt.mpr h.le]
    · subst j
      simp [f, G.loopless]
    · simp [f, h, not_lt.mpr h.le, G.symm i j]
  have hs : (∑ i, G.deg i) = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f i j := by
    simp only [BookGraph.deg, he, sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i)]
  simp only [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  obtain ⟨k, hk⟩ := hN
  rw [show (N : ℤ) = 2*k + 1 by omega] at hs
  exact ⟨(∑ i, ∑ j, f i j) - k * p, by linarith⟩

private theorem regular_row {p : ℤ} (hp : ∀ i, G.deg i = p) (i : Fin N) :
    G.w i = G.cC p := by
  rw [G.compass_row p]
  simp [BookGraph.S, BookGraph.T, BookGraph.x, hp]

theorem regular_global {d : ℕ} (hn : n = m + d) (hN : N = 4*m + 2*d + 1)
    (reg : ∀ i j, G.deg i = G.deg j) (i : Fin N) :
    let c := G.deg i - (2*(m : ℤ) + d - 1)
    G.W = N * r d c := by
  have hx (j) : G.x (G.deg i) j = 0 := sub_eq_zero.mpr (reg j i)
  rw [G.compass_global (G.deg i)]
  simp only [BookGraph.T, BookGraph.Q, hx, sum_const_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, sub_zero, BookGraph.cC, BookGraph.hC, BookGraph.aC, BookGraph.bC]
  rw [show (N : ℤ) = 4*m + 2*d + 1 by omega, show (n : ℤ) = m + (d : ℤ) by omega]
  unfold r
  ring

theorem degree_offset {d : ℕ} (hn : n = m + d) (hN : N = 4*m + 2*d + 1)
    (reg : ∀ i j, G.deg i = G.deg j) (i : Fin N) :
    let c := G.deg i - (2*(m : ℤ) + d - 1)
    Even ((d : ℤ) + c - 1) ∧ 0 ≤ r d c := by
  have hp := fun j => reg j i
  constructor
  · obtain ⟨k, hk⟩ := degree_even G ⟨2*m+d, by omega⟩ hp
    exact ⟨k-m, by omega⟩
  · have h : 0 ≤ G.W := sum_nonneg fun j _ => G.w_nonneg j
    rw [regular_global G hn hN reg i] at h
    exact nonneg_of_mul_nonneg_right h (by omega : (0 : ℤ) < N)

/-- The unbordered sign block with diagonal shift b. -/
def block (b : ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  of fun i j => 2 * G.A i j - 1 + if i = j then b else 0

private theorem block_symm (b : ℤ) (i j) : block G b i j = block G b j i := by
  simp [block, G.symm i j, eq_comm (a := i) (b := j)]

private theorem block_row (b : ℤ) (i) :
    ∑ j, block G b i j = 2 * G.deg i - N + b := by
  simp [block, sum_add_distrib, sum_sub_distrib, ← mul_sum, BookGraph.deg]

private theorem block_sq (b : ℤ) (i j) :
    (block G b * block G b) i j =
      4 * G.A2 i j - 2 * G.deg i - 2 * G.deg j + N +
      2*b*(2*G.A i j - 1) + if i = j then b^2 else 0 := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, (4*(G.A i k * G.A k j) - 2*G.A i k - 2*G.A j k + 1 +
        (if i = k then b*(2*G.A k j - 1) else 0) +
        (if k = j then b * block G b i k else 0)) := by
          refine sum_congr rfl fun k _ => ?_
          simp only [block, of_apply, G.symm j k]
          split_ifs <;> ring
    _ = _ := by
      simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, BookGraph.A2, BookGraph.deg, block]
      split <;> ring

end Graph

section Border
variable {N m n : ℕ} (d : ℕ) (c : ℤ) (G : BookGraph N m n)

/-- Bordered integer sign matrix. -/
def B : Matrix (Option (Fin N)) (Option (Fin N)) ℤ
  | none, none => q₀ d c
  | some i, some j => block G (a d c + 1) i j
  | _, _ => 1

/-- Bordered deficit matrix. -/
def K : Matrix (Option (Fin N)) (Option (Fin N)) ℤ
  | none, none => r d c
  | some i, some j => G.E i j
  | _, _ => 0

theorem B_symm (i j) : B d c G i j = B d c G j i := by
  cases i <;> cases j <;> simp only [B]
  apply block_symm

theorem K_symm (i j) : K d c G i j = K d c G j i := by
  cases i <;> cases j <;> simp only [K]
  apply G.E_symm

theorem K_nonneg (hr : 0 ≤ r d c) (i j) : 0 ≤ K d c G i j := by
  cases i <;> cases j <;> simp only [K] <;> first | omega | apply G.E_nonneg

theorem B_trace : (B d c G).trace = a d c * N + q₀ d c := by
  simp [Matrix.trace, Fintype.sum_option, B, block, G.loopless]
  ring

private theorem trace_bound (hr : ∀ i, ∑ j, K d c G i j = r d c) :
    |(B d c G * K d c G).trace - q₀ d c * r d c| ≤ r d c*N := by
  have hh (i : Fin N) : |∑ j, block G (a d c + 1) i j * G.E j i| ≤ r d c := by
    have hs := hr (some i)
    simp [Fintype.sum_option, K] at hs
    rw [← hs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    by_cases h : i = j
    · subst j
      simp [BookGraph.E]
    rw [G.E_symm j i, abs_mul, abs_of_nonneg (G.E_nonneg i j)]
    rcases G.zero_one i j with ha | ha <;> norm_num [block, h, ha]
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => hh i)
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_option, B, K]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [mul_comm (↑N : ℤ)] at h
  exact h

end Border

section Gap
variable (d m : ℕ) (c : ℤ) (G : BookGraph (4*m + 2*d + 1) m (m+d))
  (hp : ∀ i, G.deg i = 2*(m : ℤ) + d + c - 1)

include hp in
theorem K_row (i) : ∑ j, K d c G i j = r d c := by
  cases i with
  | none => simp [Fintype.sum_option, K]
  | some i =>
    simp [Fintype.sum_option, K]
    change G.w i = _
    rw [regular_row G hp, BookGraph.cC, BookGraph.hC, BookGraph.aC, BookGraph.bC]
    unfold r
    push_cast
    ring

include hp in
theorem BK_trace :
    |(B d c G * K d c G).trace - q₀ d c * r d c| ≤
      r d c*↑(4*m + 2*d + 1) :=
  trace_bound d c G (K_row d m c G hp)

include hp in
theorem _root_.all_gap_bordered_square :
    B d c G * B d c G =
      S d c m • (1 : Matrix _ _ ℤ) - (4 : ℤ) • K d c G := by
  unfold S
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases i <;> cases j
  · simp [B, K, a, r, q₀]
    ring
  · rename_i j
    simp only [B, K, one_mul, reduceCtorEq, if_false]
    simp_rw [fun k => block_symm G (a d c + 1) k j]
    rw [block_row, hp]
    unfold a q₀
    push_cast
    ring
  · simp only [B, K, mul_one, reduceCtorEq, if_false]
    rw [block_row, hp]
    unfold a q₀
    push_cast
    ring
  · rename_i i j
    simp only [B, K, Option.some.injEq]
    rw [← Matrix.mul_apply, block_sq, G.A2_eq (2*(m : ℤ) + d + c - 1)]
    simp only [BookGraph.hC, BookGraph.aC, BookGraph.bC, BookGraph.x, hp]
    unfold a
    push_cast
    split <;> ring

end Gap

section Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}

private theorem eigen_ne (h : H.IsHermitian) (i : ι) :
    (h.eigenvectorBasis i).ofLp ≠ 0 := by
  intro e
  have h₀ := h.star_eigenvectorUnitary_mulVec i
  rw [e, mulVec_zero] at h₀
  simpa using congrFun h₀ i

private theorem trace_basis (h : H.IsHermitian) (C : Matrix ι ι ℝ) (f : ι → ℝ)
    (hf : ∀ i, C *ᵥ (h.eigenvectorBasis i).ofLp = f i • (h.eigenvectorBasis i).ofLp) :
    C.trace = ∑ i, f i := by
  let U := h.eigenvectorUnitary
  have he : C * U.val = U.val * diagonal f := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (hf j) i
  calc
    _ = (C * U.val * (star U).val).trace := by rw [mul_assoc, Unitary.coe_mul_star_self, mul_one]
    _ = _ := by rw [he, trace_mul_cycle, show (star U).val * U.val = 1 from U.property.1, one_mul, trace_diagonal]

private theorem residual_eigen (h : H.IsHermitian) {C : Matrix ι ι ℝ} {S : ℝ}
    (hs : H * H = S • (1 : Matrix ι ι ℝ) - C) (i : ι) :
    C *ᵥ (h.eigenvectorBasis i).ofLp =
      (S - h.eigenvalues i ^ 2) • (h.eigenvectorBasis i).ofLp := by
  rw [show C = S • (1 : Matrix ι ι ℝ) - H * H by rw [hs, sub_sub_cancel], sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    h.mulVec_eigenvectorBasis, mulVec_smul, h.mulVec_eigenvectorBasis,
    smul_smul, sub_smul, pow_two]

private noncomputable def liftM (A : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  A.map (Int.castRingHom ℝ)

omit [DecidableEq ι] in
private theorem lift_mul (A C : Matrix ι ι ℤ) :
    liftM (A * C) = liftM A * liftM C := Matrix.map_mul

omit [DecidableEq ι] in
private theorem lift_trace (A : Matrix ι ι ℤ) : (liftM A).trace = (A.trace : ℝ) := by
  simp [liftM, Matrix.trace]

omit [Fintype ι] [DecidableEq ι] in
private theorem lift_symm (A : Matrix ι ι ℤ) (hs : ∀ i j, A i j = A j i) :
    (liftM A).IsHermitian := by
  exact IsHermitian.ext fun i j => by simp [liftM, hs j i]

private theorem lift_square {A C : Matrix ι ι ℤ} {s : ℤ}
    (hs : A * A = s • (1 : Matrix ι ι ℤ) - C) :
    liftM A * liftM A = (s : ℝ) • (1 : Matrix ι ι ℝ) - liftM C := by
  rw [← lift_mul, hs]
  ext i j
  simp only [liftM, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split <;> simp

end Spectral

section Cubic
variable {ι : Type} [Fintype ι]

private theorem row_bound {C : Matrix ι ι ℝ} {y R : ℝ} {v : ι → ℝ}
    (hn : ∀ i j, 0 ≤ C i j) (hr : ∀ i, ∑ j, C i j = R)
    (hv : v ≠ 0) (he : C *ᵥ v = y • v) : |y| ≤ R := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun k => |v k|) ⟨j, mem_univ j⟩
  have hp := lt_of_lt_of_le (abs_pos.mpr hj) (hi j (mem_univ j))
  apply le_of_mul_le_mul_right _ hp
  calc
    |y| * |v i| = |(C *ᵥ v) i| := by rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ j, |C i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, C i j * |v i| := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (hn i j)]
      exact mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (hn i j)
    _ = _ := by rw [← sum_mul, hr]

/-- Exact error of the cubic sign approximation, with y = S - x². -/
theorem cubic_identity (S x : ℝ) :
    (x * (S + (S - x^2)/2))^2 = S^3 - (S - x^2)^2 * (3*S + (S - x^2))/4 := by
  ring

private theorem cubic_bounds {x S R L U : ℝ} (hR : R < S)
    (hy : |S - x^2| ≤ R) (hu : 0 ≤ U) (hu2 : S^3 ≤ U^2)
    (hl : L^2 ≤ S^3 - R^2*(3*S+R)/4) :
    let P := x * (S + (S - x^2)/2)
    (if 0 ≤ x then L + U else 0) - U ≤ P ∧ P ≤ (if 0 ≤ x then L + U else 0) - L := by
  obtain ⟨ha,hb⟩ := abs_le.mp hy
  have hr := (abs_nonneg _).trans hy
  have hc : 0 ≤ 3*S + (S-x^2) := by linarith
  have hy2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have hi : (x * (S + (S - x^2)/2))^2 ≤ U^2 := by
    rw [cubic_identity]
    linarith [mul_nonneg (sq_nonneg (S-x^2)) hc]
  have lo : L^2 ≤ (x * (S + (S - x^2)/2))^2 := by
    rw [cubic_identity]
    linarith [mul_le_mul hy2 (add_le_add_right hb (3*S)) hc (sq_nonneg R)]
  have he := (sq_le_sq.mp hi).trans_eq (abs_of_nonneg hu)
  have he' := (le_abs_self L).trans (sq_le_sq.mp lo)
  have hd : 0 ≤ S + (S - x^2)/2 := by linarith
  split
  next hx =>
    rw [abs_of_nonneg (mul_nonneg hx hd)] at he he'
    constructor <;> linarith
  next hx =>
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hd)] at he he'
    constructor <;> linarith

/-- Count nonnegative eigenvalues, evaluating the cubic trace in the same basis. -/
theorem sign_count [DecidableEq ι] {H C : Matrix ι ι ℝ} {S R L U : ℝ}
    (h : H.IsHermitian) (hs : H * H = S • (1 : Matrix _ _ ℝ) - C)
    (hn : ∀ i j, 0 ≤ C i j) (hr : ∀ i, ∑ j, C i j = R) (hR : R < S)
    (hu : 0 ≤ U) (hu2 : S^3 ≤ U^2) (hl : L^2 ≤ S^3 - R^2*(3*S+R)/4) :
    ∃ k : ℕ, k ≤ Fintype.card ι ∧
      k*(L+U) - (Fintype.card ι : ℝ)*U ≤ S*H.trace + (H*C).trace/2 ∧
      S*H.trace + (H*C).trace/2 ≤ k*(L+U) - (Fintype.card ι : ℝ)*L := by
  let x := h.eigenvalues
  let P := fun i => x i * (S + (S - x i^2)/2)
  let F := fun i => if 0 ≤ x i then L + U else 0
  have hc := residual_eigen h hs
  have ht : (H*C).trace = ∑ i, (S - x i^2)*x i := by
    apply trace_basis h
    intro i
    rw [← mulVec_mulVec, hc, mulVec_smul, h.mulVec_eigenvectorBasis, smul_smul]
  have hP : ∑ i, P i = S*H.trace + (H*C).trace/2 := by
    rw [ht, trace_basis h H x h.mulVec_eigenvectorBasis, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold P
    ring
  have hb (i) : F i - U ≤ P i ∧ P i ≤ F i - L :=
    cubic_bounds hR (row_bound hn hr (eigen_ne h i) (hc i)) hu hu2 hl
  let t := univ.filter fun i => 0 ≤ x i
  have hf : ∑ i, F i = (t.card : ℝ)*(L+U) := by
    simp only [F, ← sum_filter, sum_const, nsmul_eq_mul, t]
  refine ⟨t.card, card_le_univ _, ?_⟩
  have h₁ := sum_le_sum (s := univ) fun i _ => (hb i).1
  have h₂ := sum_le_sum (s := univ) fun i _ => (hb i).2
  simp only [sum_sub_distrib, hf, hP, sum_const, card_univ, nsmul_eq_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Cubic

private theorem book_count {d m : ℕ} {c : ℤ} (hc : 0 ≤ r d c)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d + c - 1)
    {N A Q D s L U : ℝ} (hN : N = ↑(4*m + 2*d + 1))
    (hA : A = a d c) (hQ : Q = q₀ d c) (hD : D = r d c)
    (hs : s = N + A^2) (hR : 4*D < s)
    (hu : 0 ≤ U) (hu2 : s^3 ≤ U^2)
    (hl : L^2 ≤ s^3 - (4*D)^2*(3*s+4*D)/4) :
    ∃ (k : ℕ) (b : ℝ), (k : ℝ) ≤ N+1 ∧ |b - Q*D| ≤ D*N ∧
      k*(L+U) - (N+1)*U ≤ s*(A*N + Q) + 2*b ∧
      s*(A*N + Q) + 2*b ≤ k*(L+U) - (N+1)*L := by
  let C := (4 : ℤ) • K d c G
  have he : liftM (B d c G) * liftM (B d c G) = s • (1 : Matrix _ _ ℝ) - liftM C := by
    rw [hs, hN, hA, lift_square (all_gap_bordered_square d m c G hp)]
    simp only [S, Int.cast_add, Int.cast_natCast, Int.cast_pow, C]
  have hn (i j) : 0 ≤ liftM C i j := by
    have h := K_nonneg d c G hc i j
    change 0 ≤ ((4 * K d c G i j : ℤ) : ℝ)
    exact_mod_cast (show 0 ≤ (4:ℤ)*K d c G i j by positivity)
  have hr (i) : ∑ j, liftM C i j = 4*D := by
    simp only [C, liftM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← map_sum,
      ← mul_sum, K_row d m c G hp, hD]
    simp
  obtain ⟨k,hk,h₁,h₂⟩ := sign_count (lift_symm _ (B_symm d c G)) he hn hr hR hu hu2 hl
  have ht : (liftM (B d c G) * liftM C).trace =
      4*(((B d c G * K d c G).trace : ℤ) : ℝ) := by
    rw [← lift_mul, lift_trace]
    unfold C
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  have hb : (liftM (B d c G)).trace = A*N + Q := by
    rw [lift_trace, B_trace, hN, hA, hQ, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hcard : (Fintype.card (Option (Fin (4*m+2*d+1))) : ℝ) = N+1 := by
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, hN]
  rw [hcard, hb, ht] at h₁ h₂
  refine ⟨k, ↑(B d c G * K d c G).trace, ?_, ?_, by linarith only [h₁], by linarith only [h₂]⟩
  · rw [← hcard]
    exact_mod_cast hk
  · rw [hN, hD, hQ]
    exact_mod_cast BK_trace d m c G hp

private theorem cubic_lower {S t R : ℝ} (ht : 0 < t) (ht2 : t^2 = S)
    (hr : 0 ≤ R) (hrs : R < S) :
    (S*t - R^2/t)^2 ≤ S^3 - R^2*(3*S+R)/4 := by
  let q := R^2/t
  have hq : 0 ≤ q := by unfold q; positivity
  have he : q*t = R^2 := div_mul_cancel₀ _ ht.ne'
  have hu : q ≤ S*t := by
    apply le_of_mul_le_mul_right _ ht
    rw [he, mul_assoc, ← sq, ht2]
    nlinarith
  have h1 : (S*t)^2 = S^3 := by rw [mul_pow, ht2]; ring
  have h2 : S*t*q = S*R^2 := by rw [← he]; ring
  change (S*t - q)^2 ≤ _
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hu hq,
    mul_le_mul_of_nonneg_left hrs.le (sq_nonneg R)]

private theorem count_error {A Q D N s t k b : ℝ}
    (ha : 1 ≤ A) (hn : 0 ≤ N) (hs : s = N + A^2) (ht : 1 ≤ t)
    (hd : 0 ≤ D) (hq : |Q| ≤ A) (hk : 0 ≤ k) (hk' : k ≤ N+1)
    (hb : |b - Q*D| ≤ D*N)
    (hl : k*(s*t - (4*D)^2/t + s*t) - (N+1)*(s*t) ≤ s*(A*N + Q) + 2*b)
    (hu : s*(A*N + Q) + 2*b ≤ k*(s*t - (4*D)^2/t + s*t) - (N+1)*(s*t - (4*D)^2/t)) :
    |(2*k-N-1)*t - A*s| ≤ A^3 + A + 2*D + (4*D)^2 := by
  have hs0 : 0 < s := by nlinarith
  have hn' : N+1 ≤ s := by nlinarith
  have hq' := div_le_self (sq_nonneg (4*D)) ht
  have h₁ := mul_le_mul hk' hq' (by positivity) (by linarith : 0 ≤ N+1)
  have h₂ := mul_le_mul (show N+1-k ≤ N+1 by linarith) hq' (by positivity)
    (show 0 ≤ N+1 by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hn' (sq_nonneg (4*D))
  have hb' : |b| ≤ D*s := by
    calc
      _ ≤ |b - Q*D| + |Q*D| := by simpa using abs_add_le (b - Q*D) (Q*D)
      _ ≤ D*N + A*D := by
        rw [abs_mul, abs_of_nonneg hd]
        exact add_le_add hb (mul_le_mul_of_nonneg_right hq hd)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show N+A ≤ s by nlinarith) hd]
  have hqs := mul_le_mul_of_nonneg_left (abs_le.mp hq).1 hs0.le
  have hqt := mul_le_mul_of_nonneg_left (abs_le.mp hq).2 hs0.le
  have he := congrArg (fun x => A*s*x) hs
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hs0
  · linarith only [hu, h₂, h₃, (abs_le.mp hb').1, he, hqs]
  · linarith only [hl, h₁, h₃, (abs_le.mp hb').2, he, hqt,
      mul_nonneg (pow_nonneg (show 0 ≤ A by linarith) 3) hs0.le]

private theorem square_error {A s t x E : ℝ} (ha : 1 ≤ A) (hs : A^2 ≤ s)
    (ht : t^2 = s) (hx : |x*t - A*s| ≤ E) :
    |x^2 - A^2*s| ≤ E*(2*A + E) := by
  have hS : 1 ≤ s := by nlinarith
  have he0 := (abs_nonneg _).trans hx
  have he : |x*t + A*s| ≤ (2*A+E)*s := by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith
  have hh : (x^2 - A^2*s)*s = (x*t - A*s)*(x*t + A*s) := by rw [← ht]; ring
  apply le_of_mul_le_mul_right _ (show 0 < s by linarith)
  have h := mul_le_mul hx he (abs_nonneg _) he0
  rw [← abs_mul, ← hh, abs_mul, abs_of_pos (show 0 < s by linarith), ← mul_assoc] at h
  exact h

def target (d : ℕ) (c : ℤ) (m : ℕ) :=
  (a d c).natAbs^2 * (4*m + 2*d + 1 + (a d c).natAbs^2)

def margin (d : ℕ) (c : ℤ) :=
  let A := (a d c).natAbs
  let D := (r d c).natAbs
  let E := A^3 + A + 2*D + (4*D)^2
  E*(2*A + E) + 1

/-- An even square in a window independent of the book size. -/
theorem near_square {d m : ℕ} {c : ℤ} (hd : 1 ≤ d) (hc : 0 ≤ r d c)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d + c - 1) :
    ∃ j : ℕ, 4*j^2 < target d c m + margin d c ∧ target d c m < 4*j^2 + margin d c := by
  let N := (↑(4*m + 2*d + 1) : ℝ)
  let A := (a d c : ℝ)
  let Q := (q₀ d c : ℝ)
  let D := (r d c : ℝ)
  let s := N + A^2
  let t := √s
  have ha : 1 ≤ A := by unfold A; exact_mod_cast (offset_bounds hd hc).2.2.2
  have hn : 0 < N := by unfold N; positivity
  have hs : A^2 ≤ s := le_add_of_nonneg_left hn.le
  have ht2 : t^2 = s := Real.sq_sqrt (by unfold s; positivity)
  have ht : 1 ≤ t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have hr : 0 ≤ D := by unfold D; exact_mod_cast hc
  have heq : A^2 - 4*D = Q^2 := by unfold A D Q; exact_mod_cast corner d c
  have hq : |Q| ≤ A := by nlinarith [sq_abs Q]
  have hr' : 4*D < s := by unfold s; nlinarith
  obtain ⟨k,b,hk,hb,hl,hu⟩ :=
    book_count hc G hp (N := N) (A := A) (Q := Q) (D := D) (s := s)
      (L := s*t - (4*D)^2/t) (U := s*t) rfl rfl rfl rfl rfl hr'
      (by unfold t s; positivity) (by rw [mul_pow, ht2]; exact le_of_eq (by ring))
      (cubic_lower (by linarith) ht2 (by positivity) hr')
  have he := count_error ha hn.le (s := s) rfl ht hr hq
    (by positivity : 0 ≤ (k : ℝ)) hk hb hl hu
  have he' := square_error ha hs ht2 he
  let z : ℤ := k - (2*(m : ℤ) + d + 1)
  have hz : (2*(k : ℝ)-N-1)^2 = 4*(z.natAbs : ℝ)^2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    unfold z N
    push_cast
    ring
  have ca : ((a d c).natAbs : ℝ) = A := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (show 0 ≤ A by linarith)]
  have cr : ((r d c).natAbs : ℝ) = D := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hr]
  have ht' : (target d c m : ℝ) = A^2*s := by
    unfold target
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, ca]
  have hm' : (margin d c : ℝ) =
      let E := A^3 + A + 2*D + (4*D)^2
      E*(2*A + E)+1 := by
    simp only [margin, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, ca, cr]
  rw [hz, abs_le] at he'
  refine ⟨z.natAbs, ?_, ?_⟩ <;> apply (Nat.cast_lt (α := ℝ)).mp <;>
    rw [Nat.cast_add, ht', hm'] <;> push_cast <;> linarith

theorem _root_.all_gap_regular_near_square (d m : ℕ) (c : ℤ) (hd : 1 ≤ d)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d + c - 1) :
    ∃ j : ℕ, |a d c ^ 2 * S d c m - 4*(j : ℤ)^2| < (margin d c : ℤ) := by
  have hr : 0 ≤ r d c := by
    have h := K_row d m c G hp (some ⟨0, by omega⟩)
    simp [Fintype.sum_option, K] at h
    rw [← h]
    exact G.w_nonneg _
  obtain ⟨j,h₁,h₂⟩ := near_square hd hr G hp
  have he : (target d c m : ℤ) = a d c ^ 2 * S d c m := by
    unfold target S
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  refine ⟨j, ?_⟩
  rw [← he, abs_lt]
  constructor
  · have h : 4*(j : ℤ)^2 < ↑(target d c m) + (margin d c : ℤ) := by exact_mod_cast h₁
    linarith
  · have h : (target d c m : ℤ) < 4*(j : ℤ)^2 + (margin d c : ℤ) := by exact_mod_cast h₂
    linarith

theorem regular_offset {d m : ℕ} (hd : 1 ≤ d)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ i j, G.deg i = G.deg j) :
    ∃ c : ℤ, 3 - (d : ℤ) ≤ 3*c ∧ -(d : ℤ) ≤ c ∧ c ≤ 1 ∧
      Even ((d : ℤ) + c - 1) ∧ 0 ≤ r d c ∧ ∀ i, G.deg i = 2*(m : ℤ) + d + c - 1 := by
  let i : Fin (4*m+2*d+1) := ⟨0, by omega⟩
  obtain ⟨he,hr⟩ := degree_offset G (d := d) rfl rfl reg i
  obtain ⟨h₁,h₂,h₃,_⟩ := offset_bounds hd hr
  exact ⟨_, h₁, h₂, h₃, he, hr, fun j => by rw [reg j i]; ring⟩

private theorem target_mono {d : ℕ} {c : ℤ} (ha : 1 ≤ a d c) : StrictMono (target d c) := by
  intro i j h
  apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (show 0 < (a d c).natAbs by omega) 2)
  omega

/-- Encode each exception by a square index and its offset within the window. -/
private theorem count_exceptions {d : ℕ} {c : ℤ} (ha : 1 ≤ a d c) (n : ℕ) (s : Finset ℕ)
    (h : ∀ m ∈ s, m ≤ n ∧ ∃ j : ℕ, 4*j^2 < target d c m + margin d c ∧
        target d c m < 4*j^2 + margin d c) :
    s.card ≤ (Nat.sqrt (target d c n + margin d c) + 1)*(2*margin d c) := by
  let L := Nat.sqrt (target d c n + margin d c) + 1
  have he (m : s) : ∃ j : Fin L, ∃ u : Fin (2*margin d c),
      target d c m + margin d c = 4*j.val^2 + u.val := by
    obtain ⟨hm,j,h₁,h₂⟩ := h m m.property
    have hm' := (target_mono ha).monotone hm
    have hj : j < L := by
      unfold L
      apply Nat.lt_succ_of_le
      rw [Nat.le_sqrt, ← sq]
      omega
    exact ⟨⟨j,hj⟩, ⟨target d c m + margin d c - 4*j^2, by omega⟩, by simp; omega⟩
  choose j u he using he
  let f : s → Fin L × Fin (2*margin d c) := fun m => (j m, u m)
  have hf : Function.Injective f := by
    intro x y heq
    have hj : j x = j y := congrArg Prod.fst heq
    have hu : u x = u y := congrArg Prod.snd heq
    apply Subtype.ext
    apply (target_mono ha).injective
    apply Nat.add_right_cancel (m := margin d c)
    rw [he x, he y, hj, hu]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

private theorem sqrt_bound (d n : ℕ) (c : ℤ) (hn : 1 ≤ n) :
    Nat.sqrt (target d c n + margin d c) + 1 ≤
      (target d c 1 + margin d c + 1)*(Nat.sqrt n + 1) := by
  let C := target d c 1 + margin d c
  have hh : target d c n + margin d c ≤ C*n := by
    have e (i) : target d c i = 4*(a d c).natAbs^2*i + target d c 0 := by
      unfold target
      ring
    unfold C
    rw [e n, e 1]
    nlinarith [Nat.mul_le_mul_left (target d c 0 + margin d c) hn]
  have h : Nat.sqrt (target d c n + margin d c) ≤ C*(Nat.sqrt n+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq, sq (Nat.sqrt n+1)]
    exact ((Nat.sqrt_le _).trans hh).trans (Nat.mul_le_mul (by nlinarith) (Nat.lt_succ_sqrt n).le)
  change _ ≤ (C+1)*_
  rw [add_mul, one_mul]
  omega

open scoped Classical

noncomputable def regularIndices (d n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun m => ¬ ∃ G : BookGraph (4*m+2*d+1) m (m+d), ∀ i j, G.deg i = G.deg j

end AllGapReg

open AllGapReg
open scoped Classical

/-- Sum the fixed-width square counts over all feasible regular offsets. -/
theorem all_gap_regular_exceptions_sqrt (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ((Icc 1 n).filter fun m => ∃ G : BookGraph (4*m+2*d+1) m (m+d),
        ∀ i j, G.deg i = G.deg j).card ≤ C * (Nat.sqrt n + 1) := by
  let offsets := (Icc (-(d : ℤ)) 1).filter fun c => 0 ≤ r d c
  let coeff (c : ℤ) := (target d c 1 + margin d c + 1)*(2*margin d c)
  refine ⟨∑ c ∈ offsets, coeff c, ?_⟩
  intro n hn
  let windows (c : ℤ) := (Icc 1 n).filter fun m =>
    ∃ j : ℕ, 4*j^2 < target d c m + margin d c ∧ target d c m < 4*j^2 + margin d c
  apply le_trans (b := (offsets.biUnion windows).card)
  · apply card_le_card
    intro m hm
    obtain ⟨hi,G,reg⟩ := mem_filter.mp hm
    obtain ⟨c,_,h₁,h₂,_,hr,hp⟩ := regular_offset hd G reg
    exact mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,hr⟩,
      mem_filter.mpr ⟨hi, near_square hd hr G hp⟩⟩
  apply card_biUnion_le.trans
  rw [sum_mul]
  refine sum_le_sum fun c hc => ?_
  have ha := (offset_bounds hd (mem_filter.mp hc).2).2.2.2
  have h := count_exceptions ha n (windows c) (by
    intro m hm
    obtain ⟨hi,hj⟩ := mem_filter.mp hm
    exact ⟨(mem_Icc.mp hi).2,hj⟩)
  unfold coeff
  rw [mul_right_comm _ (2*margin d c)]
  exact h.trans (Nat.mul_le_mul_right _ (sqrt_bound d n c hn))

theorem all_gap_regular_density_one (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n => ((regularIndices d n).card : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨B,hB⟩ := all_gap_regular_exceptions_sqrt d hd
  let C := 2*(B : ℝ)
  have ht : Tendsto (fun n : ℕ => 1 - C / √(n : ℝ)) atTop (𝓝 1) := by
    have h := (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop C
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let P (m : ℕ) := ∃ G : BookGraph (4*m+2*d+1) m (m+d), ∀ i j, G.deg i = G.deg j
    let s := (Icc 1 n).filter P
    have h' : (s.card : ℝ) ≤ C*√(n : ℝ) := by
      have h : s.card ≤ B*(Nat.sqrt n+1) := hB n hn
      apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
      have ht : (Nat.sqrt n : ℝ) ≤ √(n : ℝ) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [sq, Real.sq_sqrt hn'.le]
        exact_mod_cast Nat.sqrt_le n
      have hn1 : 1 ≤ √(n : ℝ) := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      push_cast
      unfold C
      nlinarith
    have he : ((regularIndices d n).card : ℝ) + s.card = n := by
      exact_mod_cast (show (regularIndices d n).card + s.card = n by
        unfold regularIndices s P
        rw [add_comm, card_filter_add_card_filter_not, Nat.card_Icc]; omega)
    rw [le_div_iff₀ hn', sub_mul, one_mul, div_mul_eq_mul_div,
      show C*(n : ℝ) / √(n : ℝ) = C*√(n : ℝ) by
        rw [div_eq_iff (by positivity), mul_assoc C (√(n : ℝ)), Real.mul_self_sqrt hn'.le]]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hn', one_mul]
    exact_mod_cast (show (regularIndices d n).card ≤ n by
      exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))

namespace AllGapReg

/-- A nonnegative matrix with zero row sums vanishes. -/
theorem K_zero {d m : ℕ} {c : ℤ} (hr : r d c = 0)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d + c - 1) : K d c G = 0 := by
  have hn := K_nonneg d c G hr.ge
  ext i j
  apply le_antisymm _ (hn i j)
  calc
    _ ≤ ∑ k, K d c G i k := single_le_sum (fun k _ => hn i k) (mem_univ j)
    _ = 0 := (K_row d m c G hp i).trans hr

private theorem scalar_square_div {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} {s : ℕ} (hm : ∀ i j, M i j = M j i)
    (hs : M * M = (s : ℤ) • (1 : Matrix _ _ ℤ)) (ht : M.trace ≠ 0) :
    ∃ t : ℕ, t^2 = s ∧ (t : ℤ) ∣ M.trace := by
  have h := lift_symm M hm
  have hsq : liftM M * liftM M = (s : ℝ) • (1 : Matrix _ _ ℝ) := by
    rw [← lift_mul, hs]
    ext i j
    simp only [liftM, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp
  have hz (i) : ∃ z : ℤ, (z : ℝ) * √(s : ℝ) = h.eigenvalues i := by
    have he := congrArg (fun A => A *ᵥ (h.eigenvectorBasis i).ofLp) hsq
    dsimp only at he
    rw [← mulVec_mulVec, h.mulVec_eigenvectorBasis, mulVec_smul, h.mulVec_eigenvectorBasis,
      smul_smul, smul_mulVec, one_mulVec, smul_left_inj (eigen_ne h i)] at he
    have hl : h.eigenvalues i ^ 2 = (√(s : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), sq, he]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hl with h₁ | h₁
    · exact ⟨1, by simp [h₁]⟩
    · exact ⟨-1, by simp [h₁]⟩
  choose z hz using hz
  let Z := ∑ i, z i
  have he : (Z : ℝ) * √(s : ℝ) = M.trace := by
    unfold Z
    rw [Int.cast_sum, sum_mul, ← lift_trace, trace_basis h _ _ h.mulVec_eigenvectorBasis]
    simp_rw [hz]
  have hn : (Z : ℝ) ≠ 0 := by
    intro he'
    rw [he', zero_mul] at he
    exact ht (by exact_mod_cast he.symm)
  have hss : IsSquare s := by
    by_contra hns
    apply (irrational_sqrt_natCast_iff.mpr hns).ne_rational M.trace Z
    rw [eq_div_iff hn, mul_comm, he]
  obtain ⟨t, hts⟩ := hss
  rw [hts, Nat.cast_mul, Real.sqrt_mul_self (by positivity)] at he
  refine ⟨t, by rw [sq, hts], Z, ?_⟩
  rw [mul_comm]
  exact_mod_cast he.symm

/-- On either boundary, the square root divides the constant trace remainder. -/
theorem boundary_srg_div {d m : ℕ} {c : ℤ} (hd : 1 ≤ d) (hr : r d c = 0)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d + c - 1) :
    ∃ t : ℕ, t^2 = 4*m + 2*d + 1 + (a d c).natAbs^2 ∧
      (t : ℤ) ∣ a d c ^ 3 - q₀ d c := by
  have ha := (offset_bounds hd hr.ge).2.2.2
  have hq : -a d c ≤ q₀ d c := by nlinarith [corner d c]
  have hn : 2 ≤ (↑(4*m + 2*d + 1) : ℤ) := by omega
  have ht : (B d c G).trace ≠ 0 := by
    rw [B_trace]
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ a d c by omega)]
  let s := 4*m + 2*d + 1 + (a d c).natAbs^2
  have he : (s : ℤ) = S d c m := by
    unfold s S
    rw [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hs := all_gap_bordered_square d m c G hp
  rw [K_zero hr G hp, smul_zero, sub_zero, ← he] at hs
  obtain ⟨t,h₁,h₂⟩ := scalar_square_div (B_symm d c G) hs ht
  have h₃ : (t : ℤ) ∣ (s : ℤ) := by
    rw [← h₁, Nat.cast_pow, sq]
    exact dvd_mul_right _ _
  rw [he, S] at h₃
  rw [B_trace] at h₂
  refine ⟨t,h₁,?_⟩
  rw [show a d c ^ 3 - q₀ d c =
    a d c * (↑(4*m+2*d+1) + a d c ^ 2) - (a d c * ↑(4*m+2*d+1) + q₀ d c) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h₃ (a d c)) h₂

/-- The only gap with a vanishing boundary trace remainder is three. -/
theorem _root_.all_gap_srg_finite (d : ℕ) (hd : 1 ≤ d) (hne : d ≠ 3) :
    Set.Finite {m : ℕ | ∃ G : BookGraph (4*m + 2*d + 1) m (m+d),
      (∀ i j, G.deg i = G.deg j) ∧ G.W = 0} := by
  apply (Set.finite_Iic ((d^3 + d)^2)).subset
  rintro m ⟨G,reg,hw⟩
  let i : Fin (4*m+2*d+1) := ⟨0, by omega⟩
  let c := G.deg i - (2*(m : ℤ) + d - 1)
  have hr : r d c = 0 := by
    rw [regular_global G (d := d) rfl rfl reg i] at hw
    exact (mul_eq_zero.mp hw).resolve_left (by positivity)
  have hp (j) : G.deg j = 2*(m : ℤ) + d + c - 1 := by unfold c; rw [reg j i]; ring
  obtain ⟨t,ht,hv⟩ := boundary_srg_div hd hr G hp
  obtain ⟨_,_,hu,ha⟩ := offset_bounds hd hr.ge
  have had : a d c ≤ (d : ℤ) := by unfold a; omega
  have hq : |q₀ d c| ≤ a d c := by nlinarith [corner d c, sq_abs (q₀ d c)]
  have hpos : 0 < a d c ^ 3 - q₀ d c := by
    rcases eq_or_lt_of_le ha with he | he
    · rw [← he] at hq ⊢
      unfold a at he
      unfold q₀ at hq ⊢
      omega
    · have hsq : 1 < a d c ^ 2 := by nlinarith
      nlinarith [(abs_le.mp hq).2, mul_lt_mul_of_pos_left hsq (by omega : 0 < a d c)]
  have ht' : (t : ℤ) ≤ (d : ℤ)^3 + d := by
    apply (Int.le_of_dvd hpos hv).trans
    have hpow : a d c ^ 3 ≤ (d : ℤ)^3 := by gcongr
    linarith [(abs_le.mp hq).1]
  have hb := Nat.pow_le_pow_left (show t ≤ d^3+d by exact_mod_cast ht') 2
  exact Set.mem_Iic.mpr (by omega)

end AllGapReg

theorem top_regular_forces_srg_div (d m : ℕ) (hd : 2 ≤ d) (heven : Even d) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d) :
    ∃ t : ℕ, Odd t ∧ t^2 = 4*m + (d+1)^2 ∧ t ∣ d*(d^2+1) := by
  obtain ⟨t, ht, hv⟩ := boundary_srg_div (d := d) (c := 1) (by omega)
    (by simp [r]) G (fun i => by rw [hp]; ring)
  rw [show a d 1 = (d : ℤ) by unfold a; ring, Int.natAbs_natCast] at ht
  rw [show a d 1 ^ 3 - q₀ d 1 = (d : ℤ)*(d^2+1) by unfold a q₀; ring] at hv
  have ho : Odd t := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
    obtain ⟨l, hl⟩ := heven
    rw [hk, hl] at ht
    ring_nf at ht
    omega
  exact ⟨t,ho,by rw [ht]; ring,by exact_mod_cast hv⟩

theorem bot_regular_forces_srg_div (a m : ℕ) (ha : 2 ≤ a) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*a + 1) m (m+3*a))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + 2*a) :
    ∃ t : ℕ, t^2 = 4*m + 6*a + 1 + a^2 ∧ t ∣ a*(a^2-1) := by
  revert hp G
  rw [show 4*m + 6*a + 1 = 4*m + 2*(3*a) + 1 by ring]
  intro G hp
  obtain ⟨t,ht,hv⟩ := boundary_srg_div (d := 3*a) (c := 1-(a : ℤ)) (by omega)
    (by unfold r; push_cast; ring) G (fun i => by rw [hp]; push_cast; ring)
  rw [show AllGapReg.a (3*a) (1-(a : ℤ)) = a by unfold AllGapReg.a; push_cast; ring,
    Int.natAbs_natCast] at ht
  have h₁ : 1 ≤ a^2 := by nlinarith
  rw [show AllGapReg.a (3*a) (1-(a : ℤ)) ^ 3 - q₀ (3*a) (1-(a : ℤ)) =
      (↑(a*(a^2-1) : ℕ) : ℤ) by
        unfold AllGapReg.a q₀
        push_cast [Nat.cast_sub h₁]
        ring] at hv
  exact ⟨t, ht, Int.natCast_dvd_natCast.mp hv⟩

theorem gap1_regular_impossible (m : ℕ) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 3) m (m+1)) (reg : ∀ i j, G.deg i = G.deg j) : False := by
  obtain ⟨c,hl,_,hu,⟨k,hk⟩,_⟩ := regular_offset (d := 1) (by decide) G reg
  omega

theorem gap2_regular_forces_m4 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 5) m (m+2)) (reg : ∀ i j, G.deg i = G.deg j) : m = 4 := by
  obtain ⟨c,hl,_,hu,_,_,hp⟩ := regular_offset (d := 2) (by decide) G reg
  obtain ⟨t,ho,ht,hv⟩ := top_regular_forces_srg_div 2 m le_rfl (by decide) hm G
    (fun i => by have := hp i; omega)
  have h : t ∣ 5 := ho.coprime_two_left.symm.dvd_of_dvd_mul_left hv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h with h | h <;> subst t <;> omega

theorem gap3_regular_forces_square (m : ℕ) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 7) m (m+3)) (reg : ∀ i j, G.deg i = G.deg j) :
    IsSquare (m+2) := by
  obtain ⟨c,hl,_,hu,⟨k,hk⟩,hr,hp⟩ := regular_offset (d := 3) (by decide) G reg
  have hc : c = 0 := by omega
  subst c
  obtain ⟨t,ht,_⟩ := boundary_srg_div (d := 3) (c := 0) (by decide) (by decide) G hp
  norm_num [a] at ht
  have he : Even (t^2) := ⟨2*m+4, by omega⟩
  obtain ⟨j,hj⟩ := (Nat.even_pow.mp he).1
  rw [hj] at ht
  exact ⟨j, by nlinarith⟩

theorem gap6_regular_forces_330_or_3068 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 13) m (m+6)) (reg : ∀ i j, G.deg i = G.deg j) :
    m = 330 ∨ m = 3068 := by
  obtain ⟨c,hl,_,hu,⟨k,hk⟩,_,hp⟩ := regular_offset (d := 6) (by decide) G reg
  rcases (show c = -1 ∨ c = 1 by omega) with hc | hc
  · obtain ⟨t,ht,hv⟩ := bot_regular_forces_srg_div 2 m le_rfl hm G
      (fun i => by have := hp i; omega)
    have ht6 : t ≤ 6 := Nat.le_of_dvd (by decide) hv
    interval_cases t <;> omega
  · obtain ⟨t,ho,ht,hv⟩ := top_regular_forces_srg_div 6 m (by decide) (by decide) hm G
      (fun i => by have := hp i; omega)
    have h : t ∣ 111 := ho.coprime_two_left.symm.dvd_of_dvd_mul_left hv
    have hd : ∀ i : Fin 112, i.val ∣ 111 →
        i.val = 1 ∨ i.val = 3 ∨ i.val = 37 ∨ i.val = 111 := by decide
    rcases hd ⟨t,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h with h | h | h | h <;>
      change t = _ at h <;> subst t <;> omega

theorem gap8_top_regular_forces_22_or_1036 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 17) m (m+8)) (hp : ∀ i, G.deg i = 2*(m : ℤ) + 8) :
    m = 22 ∨ m = 1036 := by
  obtain ⟨t,ho,ht,hv⟩ := top_regular_forces_srg_div 8 m (by decide) (by decide) hm G hp
  have h : t ∣ 65 := (ho.coprime_two_left.symm.pow_right 3).dvd_of_dvd_mul_left hv
  have hd : ∀ i : Fin 66, i.val ∣ 65 →
      i.val = 1 ∨ i.val = 5 ∨ i.val = 13 ∨ i.val = 65 := by decide
  rcases hd ⟨t,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h with h | h | h | h <;>
    change t = _ at h <;> subst t <;> omega

theorem gap8_m28_regular_impossible (G : BookGraph 129 28 36)
    (reg : ∀ i j, G.deg i = G.deg j) : False := by
  obtain ⟨c,hl,_,hu,⟨j,hj⟩,hr,hp⟩ := regular_offset (d := 8) (m := 28) (by decide) G reg
  rcases (show c = 1 ∨ c = -1 by omega) with hc | hc
  · have := gap8_top_regular_forces_22_or_1036 28 (by decide) G
      (fun i => by have := hp i; omega)
    omega
  subst c
  obtain ⟨k,b,_,hb,hlo,hhi⟩ :=
    book_count (d := 8) (m := 28) hr G hp (N := 129) (A := 4) (Q := 0) (D := 4)
      (s := 145) (L := 1737.7) (U := 1746.1) (by norm_num) (by norm_num [a])
      (by norm_num [q₀]) (by norm_num [r]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [abs_le] at hb
  norm_num at hb hlo hhi
  rcases le_or_gt k 86 with hk | hk
  · have hk' : (k : ℝ) ≤ 86 := by exact_mod_cast hk
    linarith only [hk',hb,hhi]
  · have hk' : (87 : ℝ) ≤ k := by exact_mod_cast (show 87 ≤ k by omega)
    linarith only [hk',hb,hlo]
