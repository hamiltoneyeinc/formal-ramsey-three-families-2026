import UniversalRamsey
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open UniversalCompass Finset Matrix Filter Topology

set_option maxHeartbeats 1200000

namespace OddGapReg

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
    G.W = N * ((d : ℤ) - 3 + (6 - d)*c - 3*c^2) := by
  have hx (j) : G.x (G.deg i) j = 0 := sub_eq_zero.mpr (reg j i)
  rw [G.compass_global (G.deg i)]
  simp only [BookGraph.T, BookGraph.Q, hx, sum_const_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, sub_zero, BookGraph.cC, BookGraph.hC, BookGraph.aC, BookGraph.bC]
  rw [show (N : ℤ) = 4*m + 2*d + 1 by omega, show (n : ℤ) = m + (d : ℤ) by omega]
  ring

private theorem degree_offset {d : ℕ} (hn : n = m + d) (hN : N = 4*m + 2*d + 1)
    (reg : ∀ i j, G.deg i = G.deg j) (i : Fin N) :
    let c := G.deg i - (2*(m : ℤ) + d - 1)
    Even (G.deg i) ∧ 0 ≤ (d : ℤ) - 3 + (6 - d)*c - 3*c^2 := by
  have hp := fun j => reg j i
  constructor
  · exact degree_even G ⟨2*m+d, by omega⟩ hp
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
variable {N m n : ℕ} (d : ℕ) (G : BookGraph N m n)

/-- Bordered integer sign matrix. -/
def B : Matrix (Option (Fin N)) (Option (Fin N)) ℤ
  | none, none => 4 - d
  | some i, some j => block G (d - 1) i j
  | _, _ => 1

/-- Bordered deficit matrix. -/
def K : Matrix (Option (Fin N)) (Option (Fin N)) ℤ
  | none, none => d - 3
  | some i, some j => G.E i j
  | _, _ => 0

theorem B_symm (i j) : B d G i j = B d G j i := by
  cases i <;> cases j <;> simp only [B]
  apply block_symm

theorem K_symm (i j) : K d G i j = K d G j i := by
  cases i <;> cases j <;> simp only [K]
  apply G.E_symm

theorem K_nonneg (hd : 3 ≤ d) (i j) : 0 ≤ K d G i j := by
  cases i <;> cases j <;> simp only [K] <;> first | omega | apply G.E_nonneg

theorem B_trace : (B d G).trace = ((d : ℤ) - 2) * N + (4 - d) := by
  simp [Matrix.trace, Fintype.sum_option, B, block, G.loopless]
  ring

private theorem trace_bound (hr : ∀ i, ∑ j, K d G i j = (d : ℤ) - 3) :
    |(B d G * K d G).trace + ((d : ℤ) - 3)*(d - 4)| ≤ (d - 3 : ℤ)*N := by
  have hh (i : Fin N) : |∑ j, block G (d - 1) i j * G.E j i| ≤ (d : ℤ) - 3 := by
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
  apply le_trans _ h
  apply le_of_eq
  congr 1
  ring

end Border

section Gap
variable (d m : ℕ) (G : BookGraph (4*m + 2*d + 1) m (m+d))
  (hp : ∀ i, G.deg i = 2*(m : ℤ) + d - 1)

include hp in
theorem K_row (i) : ∑ j, K d G i j = (d : ℤ) - 3 := by
  cases i with
  | none => simp [Fintype.sum_option, K]
  | some i =>
    simp [Fintype.sum_option, K]
    change G.w i = _
    rw [regular_row G hp, BookGraph.cC, BookGraph.hC, BookGraph.aC, BookGraph.bC]
    push_cast
    ring

include hp in
theorem BK_trace :
    |(B d G * K d G).trace + ((d : ℤ) - 3)*(d - 4)| ≤
      (d - 3 : ℤ)*↑(4*m + 2*d + 1) :=
  trace_bound d G (K_row d m G hp)

include hp in
theorem square :
    B d G * B d G =
      ((↑(4*m + 2*d + 1) : ℤ) + (d - 2 : ℤ)^2) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • K d G := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases i <;> cases j
  · simp [B, K]
    ring
  · rename_i j
    simp only [B, K, one_mul, reduceCtorEq, if_false]
    simp_rw [fun k => block_symm G ((d : ℤ) - 1) k j]
    rw [block_row, hp]
    push_cast
    ring
  · simp only [B, K, mul_one, reduceCtorEq, if_false]
    rw [block_row, hp]
    push_cast
    ring
  · rename_i i j
    simp only [B, K, Option.some.injEq]
    rw [← Matrix.mul_apply, block_sq, G.A2_eq (2*(m : ℤ) + d - 1)]
    simp only [BookGraph.hC, BookGraph.aC, BookGraph.bC, BookGraph.x, hp]
    push_cast
    split <;> ring

end Gap

end OddGapReg

open OddGapReg

theorem general_gap_bordered_square (d m : ℕ) (_hd : 3 ≤ d) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d - 1) :
    B d G * B d G =
      ((↑(4*m + 2*d + 1) : ℤ) + (d - 2 : ℤ)^2) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • K d G :=
  square d m G hp

theorem gap5_regular_degree_unique (m : ℕ) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 11) m (m + 5)) (reg : ∀ i j, G.deg i = G.deg j)
    (i) : G.deg i = 2*(m : ℤ) + 4 := by
  obtain ⟨he,h⟩ := degree_offset G (d := 5) rfl rfl reg i
  rw [Int.even_iff] at he
  norm_num at h
  by_contra hn
  have hc : G.deg i ≤ 2*(m : ℤ) + 2 ∨ 2*(m : ℤ) + 6 ≤ G.deg i := by omega
  rcases hc with hc | hc <;> nlinarith [sq_nonneg (G.deg i - (2*(m : ℤ) + 5))]

theorem gap7_regular_degree_unique (m : ℕ) (_hm : 1 ≤ m)
    (G : BookGraph (4*m + 15) m (m + 7)) (reg : ∀ i j, G.deg i = G.deg j)
    (i) : G.deg i = 2*(m : ℤ) + 6 := by
  obtain ⟨he,h⟩ := degree_offset G (d := 7) rfl rfl reg i
  rw [Int.even_iff] at he
  norm_num at h
  by_contra hn
  have hc : G.deg i ≤ 2*(m : ℤ) + 4 ∨ 2*(m : ℤ) + 8 ≤ G.deg i := by omega
  rcases hc with hc | hc <;> nlinarith [sq_nonneg (G.deg i - (2*(m : ℤ) + 5))]

namespace OddGapReg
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

section Four
variable {m : ℕ} (G : BookGraph (4*m + 9) m (m+4)) (reg : ∀ i j, G.deg i = G.deg j)

include reg in
private theorem four_degree (i) : G.deg i = 2*(m : ℤ) + 4 := by
  obtain ⟨he,h⟩ := degree_offset G (d := 4) rfl rfl reg i
  rw [Int.even_iff] at he
  norm_num at h
  by_contra hn
  have hc : G.deg i ≤ 2*(m : ℤ) + 2 ∨ 2*(m : ℤ) + 6 ≤ G.deg i := by omega
  rcases hc with hc | hc <;> nlinarith [sq_nonneg (G.deg i - (2*(m : ℤ) + 3))]

include reg in
theorem four_srg (i j) :
    G.A2 i j + 5 * G.A i j - (if i = j then (m : ℤ) else 0) = m + (4 : ℤ) := by
  have hp := four_degree G reg
  have hw : G.w i = 0 := by
    rw [regular_row G hp, BookGraph.cC, BookGraph.hC, BookGraph.aC, BookGraph.bC]
    push_cast
    ring
  have he := (sum_eq_zero_iff_of_nonneg (fun k _ => G.E_nonneg i k)).mp hw j (mem_univ j)
  rw [G.A2_eq (2*(m : ℤ) + 4), he]
  simp only [BookGraph.hC, BookGraph.aC, BookGraph.bC, BookGraph.x, hp]
  push_cast
  split <;> ring

/-- On the constant line H = 2A + 5I - J acts by 4, and H² = D I - J. -/
private theorem four_trace {N : ℕ} {H J : Matrix (Fin N) (Fin N) ℝ}
    (h : H.IsHermitian) (hs : H * H = ((N : ℝ) + 16) • (1 : Matrix _ _ ℝ) - J)
    (hj : H * J = (4 : ℝ) • J) (ht : H.trace = 4*(N : ℝ)) (hu : J.trace = N)
    (hn : 0 < N) : ∃ z : ℤ, (z : ℝ) * √((N : ℝ) + 16) = 4*((N : ℝ) - 1) := by
  let c := fun i => (N : ℝ) + 16 - h.eigenvalues i ^ 2
  have hc := residual_eigen h hs
  have hz (i) : ∃ z : ℤ, (z : ℝ) * √((N : ℝ) + 16) =
      h.eigenvalues i - (4 / (N : ℝ)) * c i := by
    by_cases h0 : c i = 0
    · have hsq : h.eigenvalues i ^ 2 = (√((N : ℝ) + 16)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        exact (sub_eq_zero.mp h0).symm
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h1 | h1
      · exact ⟨1, by simp [h0, h1]⟩
      · exact ⟨-1, by simp [h0, h1]⟩
    · have he := congrArg (fun M => M *ᵥ (h.eigenvectorBasis i).ofLp) hj
      dsimp only at he
      rw [← mulVec_mulVec, hc, mulVec_smul, h.mulVec_eigenvectorBasis, smul_mulVec,
        hc, smul_smul, smul_smul, smul_left_inj (eigen_ne h i)] at he
      have hl : h.eigenvalues i = 4 := mul_left_cancel₀ h0 (he.trans (mul_comm _ _))
      refine ⟨0, ?_⟩
      simp only [c, hl, Int.cast_zero, zero_mul]
      field_simp
      ring
  choose z hz using hz
  refine ⟨∑ i, z i, ?_⟩
  rw [Int.cast_sum, sum_mul]
  simp_rw [hz]
  rw [sum_sub_distrib, ← mul_sum, ← trace_basis h J c hc, hu,
    ← trace_basis h H h.eigenvalues h.mulVec_eigenvectorBasis, ht]
  field_simp

include reg in
private theorem four_root :
    ∃ z : ℤ, (z : ℝ) * √(↑(4*m + 25) : ℝ) = ↑(4 * (4*m + 8) : ℕ) := by
  let J : Matrix (Fin (4*m+9)) (Fin (4*m+9)) ℤ := of fun _ _ => 1
  have hs : block G 5 * block G 5 =
      ((↑(4*m+9) : ℤ) + 16) • (1 : Matrix _ _ ℤ) - J := by
    ext i j
    rw [block_sq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      four_degree G reg i, four_degree G reg j]
    have h := four_srg G reg i j
    simp only [J, of_apply]
    push_cast
    split_ifs at * <;> linarith
  have hj : block G 5 * J = (4 : ℤ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, block_row, four_degree G reg]
    ring
  have hs' := lift_square hs
  rw [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at hs'
  have h := four_trace (lift_symm _ (block_symm G 5)) hs'
    (by rw [← lift_mul, hj]; ext; simp [liftM, J])
    (by rw [lift_trace]; simp [Matrix.trace, block, G.loopless]; ring)
    (by rw [lift_trace]; simp [Matrix.trace, J]) (by omega)
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  push_cast at hz ⊢
  rw [show (4 : ℝ)*m + 25 = 4*m + 9 + 16 by ring, hz]
  ring

end Four

end OddGapReg

theorem gap4_regular_forces_m66 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 9) m (m + 4)) (reg : ∀ i j, G.deg i = G.deg j) : m = 66 := by
  obtain ⟨z, hz⟩ := four_root G reg
  have hn : (z : ℝ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hz
    exact (by positivity : (0 : ℝ) < ↑(4 * (4*m + 8) : ℕ)).ne hz
  have hs : IsSquare (4*m + 25) := by
    by_contra he
    apply (irrational_sqrt_natCast_iff.mpr he).ne_rational (↑(4*(4*m+8) : ℕ)) z
    rw [eq_div_iff hn, mul_comm, Int.cast_natCast]
    exact hz
  obtain ⟨t, ht⟩ := hs
  rw [ht, Nat.cast_mul, Real.sqrt_mul_self (by positivity)] at hz
  have hd : t ∣ 4*(4*m+8) := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨z, ?_⟩
    rw [mul_comm (t : ℤ)]
    exact_mod_cast hz.symm
  have ho : Odd t := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
    rw [hk] at ht
    apply (show 4*m + 25 ≠ 4*(k*k) by omega)
    rw [ht]
    ring
  have ht4 : t ∣ 4*m+8 := (ho.coprime_two_left.symm.pow_right 2).dvd_of_dvd_mul_left hd
  have h17 : t ∣ 17 := by
    have hu := Nat.dvd_sub (dvd_mul_right t t) ht4
    rwa [← ht, show 4*m+25 - (4*m+8) = 17 by omega] at hu
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp h17 with h | h <;>
    subst t <;> omega

theorem gap4_regular_impossible_all_m (m : ℕ) (hm : 1 ≤ m) (h66 : m ≠ 66)
    (G : BookGraph (4*m + 9) m (m + 4)) (reg : ∀ i j, G.deg i = G.deg j) : False :=
  h66 (gap4_regular_forces_m66 m hm G reg)

namespace OddGapReg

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

private theorem book_count {d m : ℕ} (hd : 3 ≤ d)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d - 1)
    {N S L U : ℝ} (hN : N = ↑(4*m + 2*d + 1))
    (hs : S = N + ((d : ℝ) - 2)^2) (hR : 4*((d : ℝ)-3) < S)
    (hu : 0 ≤ U) (hu2 : S^3 ≤ U^2)
    (hl : L^2 ≤ S^3 - (4*((d : ℝ)-3))^2*(3*S+4*(d-3))/4) :
    ∃ (k : ℕ) (b : ℝ), (k : ℝ) ≤ N+1 ∧ |b + ((d : ℝ)-3)*(d-4)| ≤ (d-3)*N ∧
      k*(L+U) - (N+1)*U ≤ S*((d-2)*N + (4-d)) + 2*b ∧
      S*((d-2)*N + (4-d)) + 2*b ≤ k*(L+U) - (N+1)*L := by
  let C := (4 : ℤ) • K d G
  have he : liftM (B d G) * liftM (B d G) = S • (1 : Matrix _ _ ℝ) - liftM C := by
    rw [hs, hN]
    convert lift_square (square d m G hp) using 2
    push_cast
    rfl
  have hn (i j) : 0 ≤ liftM C i j := by
    have h := K_nonneg d G hd i j
    simp only [C, liftM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    change 0 ≤ ((4 * K d G i j : ℤ) : ℝ)
    exact_mod_cast (show 0 ≤ (4:ℤ)*K d G i j by positivity)
  have hr (i) : ∑ j, liftM C i j = 4*((d : ℝ)-3) := by
    simp only [C, liftM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← map_sum,
      ← mul_sum, K_row d m G hp]
    simp
  obtain ⟨k,hk,h₁,h₂⟩ := sign_count (lift_symm _ (B_symm d G)) he hn hr hR hu hu2 hl
  have ht : (liftM (B d G) * liftM C).trace =
      4*(((B d G * K d G).trace : ℤ) : ℝ) := by
    rw [← lift_mul, lift_trace]
    unfold C
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  have hb : (liftM (B d G)).trace = ((d : ℝ)-2)*N + (4-d) := by
    rw [lift_trace, B_trace, hN]
    push_cast
    rfl
  have hc : (Fintype.card (Option (Fin (4*m+2*d+1))) : ℝ) = N+1 := by
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, hN]
  rw [hc, hb, ht] at h₁ h₂
  refine ⟨k, ↑(B d G * K d G).trace, ?_, ?_, by linarith only [h₁], by linarith only [h₂]⟩
  · rw [← hc]
    exact_mod_cast hk
  · rw [hN]
    exact_mod_cast BK_trace d m G hp

end OddGapReg

theorem gap7_m18_regular_impossible (G : BookGraph 87 18 25)
    (reg : ∀ i j, G.deg i = G.deg j) : False := by
  have hp : ∀ i, G.deg i = 2*(18 : ℤ) + 7 - 1 := by
    intro i
    rw [gap7_regular_degree_unique 18 (by decide) G reg]
    norm_num
  obtain ⟨k,b,_,hb,hl,hu⟩ :=
    book_count (d := 7) (m := 18) (by decide) G hp (N := 87) (S := 112)
      (L := 1175.75) (U := 1185.3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at hb
  norm_num at hb hl hu
  rcases le_or_gt k 64 with hk | hk
  · have hk' : (k : ℝ) ≤ 64 := by exact_mod_cast hk
    linarith
  · have hk' : (65 : ℝ) ≤ k := by exact_mod_cast (show 65 ≤ k by omega)
    linarith

namespace OddGapReg

/-- S and the target a²S, in natural numbers for counting. -/
def size (d m : ℕ) := 4*m + 2*d + 1 + (d-2)^2
def target (d m : ℕ) := (d-2)^2 * size d m

/-- A common margin at both ends of each band. -/
def margin (d : ℕ) := let a := d-2; (a^3 + 21*a)*(3*a + 21) + 1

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

private theorem count_error {a N S t R k b : ℝ}
    (ha : 3 ≤ a) (hn : 0 ≤ N) (hs : S = N + a^2)
    (ht : a ≤ t) (hr : R = 4*(a-1)) (hk : 0 ≤ k) (hk' : k ≤ N+1)
    (hb : |b + (a-1)*(a-2)| ≤ (a-1)*N)
    (hl : k*(S*t - R^2/t + S*t) - (N+1)*(S*t) ≤ S*(a*N + (2-a)) + 2*b)
    (hu : S*(a*N + (2-a)) + 2*b ≤ k*(S*t - R^2/t + S*t) - (N+1)*(S*t - R^2/t)) :
    |(2*k-N-1)*t - a*S| ≤ a^3 + 21*a := by
  have hs0 : 0 < S := by nlinarith
  have ht0 : 0 < t := by linarith
  have hq : R^2/t ≤ 16*a := by
    rw [div_le_iff₀ ht0, hr]
    nlinarith
  have hn' : N+1 ≤ S := by nlinarith
  have hqa := mul_le_mul_of_nonneg_left hq hk
  have hqb := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hk')
  have hk1 := mul_le_mul_of_nonneg_right (hk'.trans hn') (show 0 ≤ 16*a by linarith)
  have hk2 := mul_le_mul_of_nonneg_right (show N+1-k ≤ S by linarith)
    (show 0 ≤ 16*a by linarith)
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have hb' : (a-1)*N + (a-1)*(a-2) ≤ 2*a*S := by
    nlinarith [mul_le_mul_of_nonneg_left (show N ≤ S by linarith) (show 0 ≤ a by linarith),
      mul_le_mul_of_nonneg_left (show 1 ≤ a by linarith) hs0.le]
  have hba : -2*a*S ≤ b ∧ b ≤ 2*a*S := by
    constructor <;> nlinarith
  have he := congrArg (fun x => a*S*x) hs
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hs0
    linarith only [hu, hqb, hk2, hba.1, he, hs0]
  · apply le_of_mul_le_mul_left _ hs0
    linarith only [hl, hqa, hk1, hba.2, he, mul_le_mul_of_nonneg_right ha hs0.le, hs0,
      mul_nonneg (pow_nonneg (show 0 ≤ a by linarith) 3) hs0.le]

private theorem square_error {a S t x : ℝ} (ha : 3 ≤ a) (hs : a^2 ≤ S)
    (ht : t^2 = S) (hx : |x*t - a*S| ≤ a^3 + 21*a) :
    |x^2 - a^2*S| ≤ (a^3 + 21*a)*(3*a + 21) := by
  have hS : 0 < S := by nlinarith
  have hD : a^3 + 21*a ≤ (a+21)*S := by
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ a by linarith)]
  have he : |x*t + a*S| ≤ (3*a+21)*S := by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith
  have hh : (x^2 - a^2*S)*S = (x*t - a*S)*(x*t + a*S) := by rw [← ht]; ring
  apply le_of_mul_le_mul_right _ hS
  have h := mul_le_mul hx he (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul, ← hh, abs_mul, abs_of_pos hS, ← mul_assoc] at h
  exact h

/-- A graph forces a²S into a fixed-width neighborhood of an even square. -/
theorem near_square {d m : ℕ} (hd : 5 ≤ d)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d - 1) :
    ∃ j : ℕ, 4*j^2 < target d m + margin d ∧ target d m < 4*j^2 + margin d := by
  let N := (↑(4*m + 2*d + 1) : ℝ)
  let a := (d : ℝ)-2
  let S := N + a^2
  let t := √S
  let R := 4*((d : ℝ)-3)
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 3 ≤ a := by unfold a; linarith
  have hn : 0 ≤ N := by unfold N; positivity
  have hs : a^2 ≤ S := le_add_of_nonneg_left hn
  have ht2 : t^2 = S := Real.sq_sqrt (by unfold S; positivity)
  have ht : a ≤ t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have hr : 0 ≤ R := by unfold R; linarith
  have hr' : R < S := by
    have h : 2*(d : ℝ)+1 ≤ N := by unfold N; push_cast; linarith
    unfold S a R
    nlinarith [sq_nonneg ((d : ℝ)-3)]
  obtain ⟨k,b,hk,hb,hl,hu⟩ :=
    book_count (by omega : 3 ≤ d) G hp (N := N) (S := S) (L := S*t - R^2/t)
      (U := S*t) rfl rfl hr' (by have := hr.trans hr'.le; unfold t; positivity)
      (by rw [mul_pow, ht2]; exact le_of_eq (by ring))
      (cubic_lower (by linarith) ht2 hr hr')
  rw [show (d : ℝ)-3 = a-1 by unfold a; ring, show (d : ℝ)-4 = a-2 by unfold a; ring] at hb
  rw [show (4 : ℝ)-d = 2-a by unfold a; ring] at hl hu
  have he := count_error ha hn (S := S) rfl ht (R := R) (by unfold R a; ring)
    (by positivity : 0 ≤ (k : ℝ)) hk hb hl hu
  have he' := square_error ha hs ht2 he
  let z : ℤ := k - (2*(m : ℤ) + d + 1)
  have hz : (2*(k : ℝ)-N-1)^2 = 4*(z.natAbs : ℝ)^2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    unfold z N
    push_cast
    ring
  have ht' : (target d m : ℝ) = a^2*S := by
    unfold target size S a N
    push_cast [Nat.cast_sub (show 2 ≤ d by omega)]
    rfl
  have hm' : (margin d : ℝ) = (a^3 + 21*a)*(3*a + 21)+1 := by
    unfold margin a
    push_cast [Nat.cast_sub (show 2 ≤ d by omega)]
    rfl
  rw [hz, abs_le] at he'
  refine ⟨z.natAbs, ?_, ?_⟩ <;> apply (Nat.cast_lt (α := ℝ)).mp <;>
    rw [Nat.cast_add, ht', hm'] <;> push_cast <;> linarith

end OddGapReg

theorem odd_gap_p_regular_band_impossible (d m j : ℕ) (hd : 5 ≤ d) (_hodd : Odd d)
    (_hm : 1 ≤ m) (hlo : 4*j^2 + margin d ≤ target d m)
    (hhi : target d m + margin d ≤ 4*(j+1)^2)
    (G : BookGraph (4*m + 2*d + 1) m (m+d))
    (hp : ∀ i, G.deg i = 2*(m : ℤ) + d - 1) : False := by
  obtain ⟨l,hl,hu⟩ := near_square hd G hp
  rcases le_or_gt l j with h | h
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show j+1 ≤ l by omega) 2
    omega

namespace OddGapReg

open scoped Classical

/-- Positive indices up to n excluding every graph of the prescribed degree. -/
noncomputable def indices (d n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun m => ∀ G : BookGraph (4*m + 2*d + 1) m (m+d),
    (∀ i, G.deg i = 2*(m : ℤ) + d - 1) → False

/-- Positive indices up to n excluding all regular graphs, with no prescribed degree. -/
noncomputable def regularIndices (d n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun m => ∀ G : BookGraph (4*m + 2*d + 1) m (m+d),
    (∀ i j, G.deg i = G.deg j) → False

/-- Every sufficiently large band contains a positive index. -/
theorem band_nonempty {d j : ℕ} (hd : 5 ≤ d) (hj : target d 1 + 2*margin d ≤ 8*j) :
    ∃ m : ℕ, 1 ≤ m ∧ 4*j^2 + margin d ≤ target d m ∧
      target d m + margin d ≤ 4*(j+1)^2 := by
  let step := 4*(d-2)^2
  let x := 4*j^2 + margin d
  have hs : 0 < step := by
    unfold step
    have : 0 < d-2 := by omega
    positivity
  have he : target d (x/step + 1) = step*(x/step) + target d 1 := by
    unfold target size step
    ring
  have hb : step ≤ target d 1 := by
    rw [show target d 1 = step + target d 0 by unfold target size step; ring]
    omega
  refine ⟨x/step + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [he]
    change x ≤ _
    have := Nat.lt_mul_div_succ x hs
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · rw [he]
    have h := Nat.mul_div_le x step
    unfold x at *
    nlinarith

private theorem target_mono {d : ℕ} (hd : 5 ≤ d) : StrictMono (target d) := by
  intro i j h
  apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (show 0 < d-2 by omega) 2)
  unfold size
  omega

/-- Encode each exception by a square index and its offset within the window. -/
theorem count_exceptions {d : ℕ} (hd : 5 ≤ d) (n : ℕ) (s : Finset ℕ)
    (h : ∀ m ∈ s, m ≤ n ∧ ∃ j : ℕ, 4*j^2 < target d m + margin d ∧
        target d m < 4*j^2 + margin d) :
    s.card ≤ (Nat.sqrt (target d n + margin d) + 1)*(2*margin d) := by
  let L := Nat.sqrt (target d n + margin d) + 1
  have he (m : s) : ∃ j : Fin L, ∃ u : Fin (2*margin d),
      target d m + margin d = 4*j.val^2 + u.val := by
    obtain ⟨hm,j,h₁,h₂⟩ := h m m.property
    have hm' := (target_mono hd).monotone hm
    have hj : j < L := by
      unfold L
      apply Nat.lt_succ_of_le
      rw [Nat.le_sqrt, ← sq]
      omega
    exact ⟨⟨j,hj⟩, ⟨target d m + margin d - 4*j^2, by omega⟩, by simp; omega⟩
  choose j u he using he
  let f : s → Fin L × Fin (2*margin d) := fun m => (j m, u m)
  have hf : Function.Injective f := by
    intro x y heq
    have hj : j x = j y := congrArg Prod.fst heq
    have hu : u x = u y := congrArg Prod.snd heq
    apply Subtype.ext
    apply (target_mono hd).injective
    apply Nat.add_right_cancel (m := margin d)
    rw [he x, he y, hj, hu]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

private theorem sqrt_bound (d n : ℕ) (hn : 1 ≤ n) :
    (↑(Nat.sqrt (target d n + margin d) + 1) : ℝ) ≤
      ((target d 1 : ℝ) + margin d + 1)*√(n : ℝ) := by
  let C := target d 1 + margin d
  have hh : target d n + margin d ≤ C*n := by
    have e (i) : target d i = 4*(d-2)^2*i + target d 0 := by
      unfold target size
      ring
    unfold C
    rw [e n, e 1]
    nlinarith [Nat.mul_le_mul_left (target d 0 + margin d) hn]
  have h := (Nat.sqrt_le _).trans hh
  have h' : (Nat.sqrt (target d n + margin d) : ℝ)^2 ≤ (C : ℝ)*n := by
    rw [sq]
    exact_mod_cast h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ √(n : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)]
  have he : (Nat.sqrt (target d n + margin d) : ℝ) ≤ (C : ℝ)*√(n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h'.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show C ≤ C^2 by nlinarith)) (by positivity))
  unfold C at he
  push_cast at he ⊢
  linarith

private theorem density {d : ℕ} (hd : 5 ≤ d) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ m, 1 ≤ m → ¬P m → ∃ j : ℕ, 4*j^2 < target d m + margin d ∧
        target d m < 4*j^2 + margin d) :
    Tendsto (fun n => (((Icc 1 n).filter P).card : ℝ) / n) atTop (𝓝 1) := by
  let C := ((target d 1 : ℝ) + margin d + 1)*(2*margin d)
  have ht : Tendsto (fun n : ℕ => 1 - C / √(n : ℝ)) atTop (𝓝 1) := by
    have h := (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop C
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let s := (Icc 1 n).filter fun m => ¬P m
    have h := count_exceptions hd n s (by
      intro m hm
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
      exact ⟨(mem_Icc.mp h₁).2, hp m (mem_Icc.mp h₁).1 h₂⟩)
    have h' : (s.card : ℝ) ≤ C*√(n : ℝ) := by
      apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      unfold C
      rw [mul_right_comm _ (2*(margin d : ℝ))]
      exact mul_le_mul_of_nonneg_right (sqrt_bound d n hn) (by positivity)
    have he : (((Icc 1 n).filter P).card : ℝ) + s.card = n := by
      exact_mod_cast (show ((Icc 1 n).filter P).card + s.card = n by
        unfold s
        rw [card_filter_add_card_filter_not, Nat.card_Icc]; omega)
    rw [le_div_iff₀ hn', sub_mul, one_mul, div_mul_eq_mul_div,
      show C*(n : ℝ) / √(n : ℝ) = C*√(n : ℝ) by
        rw [div_eq_iff (by positivity), mul_assoc C (√(n : ℝ)), Real.mul_self_sqrt hn'.le]]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hn', one_mul]
    exact_mod_cast (show ((Icc 1 n).filter P).card ≤ n by
      exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))

end OddGapReg

theorem odd_gap_p_regular_density_one (d : ℕ) (hd : 5 ≤ d) (hodd : Odd d) :
    Tendsto (fun n => (OddGapReg.indices d n).card / (n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨k, rfl⟩ := hodd
  classical
  unfold OddGapReg.indices
  apply density hd
  intro m _ h
  push Not at h
  obtain ⟨G,hp,_⟩ := h
  exact near_square hd G hp

private theorem regular_density (d : ℕ) (hd : 5 ≤ d)
    (hu : ∀ m : ℕ, 1 ≤ m → ∀ G : BookGraph (4*m + 2*d + 1) m (m+d),
      (∀ i j, G.deg i = G.deg j) → ∀ i, G.deg i = 2*(m : ℤ) + d - 1) :
    Tendsto (fun n => (regularIndices d n).card / (n : ℝ)) atTop (𝓝 1) := by
  classical
  unfold regularIndices
  apply density hd
  intro m hm h
  push Not at h
  obtain ⟨G,reg,_⟩ := h
  exact near_square hd G (hu m hm G reg)

theorem gap5_regular_density_one :
    Tendsto (fun n => (OddGapReg.regularIndices 5 n).card / (n : ℝ)) atTop (𝓝 1) := by
  apply regular_density 5 (by decide)
  intro m hm G reg i
  rw [gap5_regular_degree_unique m hm G reg]
  norm_num
  ring

theorem gap7_regular_density_one :
    Tendsto (fun n => (OddGapReg.regularIndices 7 n).card / (n : ℝ)) atTop (𝓝 1) := by
  apply regular_density 7 (by decide)
  intro m hm G reg i
  rw [gap7_regular_degree_unique m hm G reg]
  norm_num
  ring
