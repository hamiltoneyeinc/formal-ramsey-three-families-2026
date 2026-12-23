import InfiniteC4Books
import C4OddBooks
import C4RegularParity
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Quadrilaterals versus books at the second even offset

The missed pairs form a cubic graph. Its red edges form a perfect
matching, leaving at most one red edge inside each missed neighborhood.
These two mixed trace estimates locate the sign count of a translated
adjacency matrix between consecutive even integers on a set of bands.
-/

open Finset

namespace EvenT2

structure Graph (N q : ℕ) extends C4BookGraph N (q^2 - q + 2) where
  order : N = q^2 + q + 4
  hq : 4 ≤ q
  even : Even q
  degree : ∀ x, (red x).card = q + 1

variable {N q : ℕ}

def ofBook (hq : 4 ≤ q) (even : Even q) (G : C4BookGraph (q^2 + q + 4) (q^2 - q + 2)) :
    Graph (q^2 + q + 4) q where
  toC4BookGraph := G
  order := rfl
  hq := hq
  even := even
  degree := by
    have : q ≤ q^2 := by nlinarith
    exact G.degree_at_gap_two (by omega) (by omega) (by omega)

namespace Graph

variable (G : Graph N q)

def D := OddBooks.missed G.red
def M (x : Fin N) := G.red x ∩ G.D x
def Q (x : Fin N) := G.D x \ G.red x

theorem memD {x z} : z ∈ G.D x ↔ z ≠ x ∧ (G.red z ∩ G.red x).card = 0 := by
  exact OddBooks.mem_missed

theorem symD {x z} : z ∈ G.D x ↔ x ∈ G.D z := by
  rw [G.memD, G.memD, inter_comm, ne_comm]

theorem symM {x z} : z ∈ G.M x ↔ x ∈ G.M z :=
  mem_inter.trans ((and_congr G.symm G.symD).trans mem_inter.symm)

theorem no_common {x z w} (hz : z ∈ G.D x) (hw : w ∈ G.red x) (hwz : w ∈ G.red z) :
    False := by
  exact (notMem_empty w) (card_eq_zero.mp (G.memD.mp hz).2 ▸
    (mem_inter.mpr ⟨hwz, hw⟩ : w ∈ G.red z ∩ G.red x))

theorem red_ne {x z} (hz : z ∈ G.red x) : z ≠ x := by
  rintro rfl
  exact G.loopless _ hz

theorem splitD (x) : (G.Q x).card + (G.M x).card = (G.D x).card := by
  unfold Q M
  rw [inter_comm, card_sdiff_add_card_inter]

theorem second (x) (S : Finset (Fin N)) :
    (∑ y ∈ G.red x, (G.red y ∩ S).card) + (G.D x ∩ S).card +
      (if x ∈ S then 1 else 0) = S.card + (if x ∈ S then (G.red x).card else 0) := by
  rw [G.exchange, inter_comm (G.D x)]
  exact OddBooks.endpoints G.red G.c4 x S

theorem m_parity (x) : ∃ k, (G.M x).card + 2*k = (G.red x).card := by
  obtain ⟨k, hk⟩ := G.even_sum (G.red x)
  have h := G.second x (G.red x)
  rw [hk, inter_comm, if_neg (G.loopless x), if_neg (G.loopless x)] at h
  exact ⟨k, by unfold M; omega⟩

/-- Transport an edge with no common neighbor across an incident edge. -/
theorem transport {x y z} (hy : y ∈ G.red x) (ht : y ∉ G.M x) (hz : z ∈ G.M y) :
    1 + (G.red z).card ≤ (G.red x).card + (G.Q x ∩ G.red z).card := by
  have hyz := G.symM.mp hz
  have hne : z ≠ x := by rintro rfl; exact ht hyz
  have hn : z ∉ G.red x := fun h =>
    G.no_common (mem_inter.mp hz).2 (G.symm.mp hy) (G.symm.mp h)
  have hu : x ∉ G.red z := mt G.symm.mp hn
  have h := G.second x (G.red z)
  have k := G.second z (G.red x)
  rw [G.exchange, if_neg hu, if_neg hu] at h
  rw [if_neg hn, if_neg hn] at k
  have he : G.D x ∩ G.red z = G.Q x ∩ G.red z := by
    ext w
    simp only [Q, mem_inter, mem_sdiff]
    exact ⟨fun p => ⟨⟨p.1, fun hw => ht (mem_inter.mpr ⟨hy,
      (card_le_one.mp (G.c4 hne) w (mem_inter.mpr ⟨p.2, hw⟩) y
        (mem_inter.mpr ⟨(mem_inter.mp hyz).1, hy⟩)) ▸ p.1⟩)⟩, p.2⟩, fun p => ⟨p.1.1, p.2⟩⟩
  rw [he] at h
  have := card_pos.mpr (show (G.D z ∩ G.red x).Nonempty from
    ⟨y, mem_inter.mpr ⟨(mem_inter.mp hyz).2, hy⟩⟩)
  omega

theorem missing_count (x) :
    (∑ y ∈ G.red x, (G.red y).card) + (G.D x).card + 1 = N + (G.red x).card := by
  simpa using G.second x univ

variable (F : Graph N q)

theorem three_missing (x) : (F.D x).card = 3 := by
  have h := F.missing_count x
  rw [sum_const_nat (fun y _ => F.degree y), F.degree] at h
  have := F.order
  nlinarith


theorem m_pos (x) : 0 < (F.M x).card := by
  obtain ⟨k,hk⟩ := F.m_parity x
  rw [F.degree] at hk
  obtain ⟨u,hu⟩ := F.even
  omega

/-- If all three misses were red, transport from a fourth neighbor
would force a non-red miss at the same vertex. -/
theorem matching (x) : (F.M x).card = 1 ∧ (F.Q x).card = 2 := by
  have split := F.splitD x
  rw [F.three_missing] at split
  have small : (F.M x).card < (F.red x).card := by
    rw [F.degree]
    have := F.hq
    omega
  obtain ⟨y,hy,ht⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨z,hz⟩ := card_pos.mp (F.m_pos y)
  have tr := F.transport hy ht hz
  rw [F.degree, F.degree] at tr
  have le : (F.Q x ∩ F.red z).card ≤ (F.Q x).card := card_le_card inter_subset_left
  obtain ⟨k,hk⟩ := F.m_parity x
  rw [F.degree] at hk
  obtain ⟨u,hu⟩ := F.even
  omega

/-- Both ends of any red edge inside D lie in Q. -/
theorem defect_edges (i) :
    ∑ y ∈ F.D i, (F.red y ∩ F.D i).card ≤ 2 := by
  have h := sum_le_sum (s := F.D i) (f := fun y => (F.red y ∩ F.D i).card)
    (g := fun y => if y ∈ F.Q i then 1 else 0) fun y hy => by
      have sub : F.red y ∩ F.D i ⊆ (F.Q i).erase y := fun z hz => by
        obtain ⟨a,b⟩ := mem_inter.mp hz
        exact mem_erase.mpr ⟨F.red_ne a, mem_sdiff.mpr ⟨b, fun c => F.no_common hy c a⟩⟩
      split
      · rename_i hq
        have := card_le_card sub
        rwa [card_erase_of_mem hq, (F.matching i).2] at this
      · rename_i hq
        apply Nat.le_zero.mpr
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨a,b⟩ := mem_inter.mp hz
        exact hq (mem_sdiff.mpr ⟨hy, fun c => F.no_common b c (F.symm.mp a)⟩)
  have sub : F.Q i ⊆ F.D i := sdiff_subset
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr sub, (F.matching i).2] at h
  exact h

open Matrix Unitary

noncomputable section

local notation "V" => Fin N
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

def entry (S : V → Finset V) : Mat :=
  Matrix.of fun i j => if j ∈ S i then 1 else 0

def J : Mat := Matrix.of fun _ _ => 1

def shift (q : ℕ) : ℝ := q + 1 - Real.sqrt (q - 3)

def c (N q : ℕ) : ℝ := shift q / N

def A := entry F.red
def E := entry F.D
def B := A F - c N q • J

theorem entry_mul (S T : V → Finset V) (sym : ∀ {i j}, j ∈ T i ↔ i ∈ T j) (i j) :
    (entry S * entry T) i j = ((S i ∩ T j).card : ℝ) := by
  rw [Matrix.mul_apply, ← filter_mem_eq_inter, ← sum_boole, ← sum_filter]
  simp only [entry, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp [@sym j]

theorem row_mul (S : V → Finset V) (X : Mat) (i j) :
    (entry S * X) i j = ∑ k ∈ S i, X k j := by
  rw [Matrix.mul_apply]
  simp only [entry, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter]

theorem entry_J (S : V → Finset V) (sym : ∀ {i j}, j ∈ S i ↔ i ∈ S j)
    (d : ℝ) (hd : ∀ i, ((S i).card : ℝ) = d) :
    entry S * J = d • J ∧ J * entry S = d • J := by
  constructor
  · ext i j
    rw [row_mul]
    simp [J, hd]
  ext i j
  rw [Matrix.mul_apply]
  simp only [J, entry, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
  conv_lhs =>
    enter [2, k]
    rw [if_congr (sym (i := k) (j := j)) rfl rfl]
  rw [sum_boole, filter_mem_eq_inter, univ_inter, hd]

theorem squareA : A F * A F = (q : ℝ) • (1 : Mat) - E F + J := by
  ext i j
  unfold A
  rw [entry_mul _ _ F.symm]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    E, entry, J, Matrix.of_apply, smul_eq_mul, F.memD]
  by_cases ne : i = j
  · simp [ne, F.degree]
  have p := F.c4 ne
  rw [inter_comm (F.red j), if_neg ne]
  have h : (F.red i ∩ F.red j).card = 0 ∨ (F.red i ∩ F.red j).card = 1 := by omega
  rcases h with h | h <;> norm_num [h, Ne.symm ne]

theorem J_square : J (N := N) * J = (N : ℝ) • J := by
  ext i j
  simp [Matrix.mul_apply, J]

theorem AJ : A F * J = ((q : ℝ) + 1) • J ∧ J * A F = ((q : ℝ) + 1) • J :=
  entry_J _ F.symm _ (fun i => by simp [F.degree])

theorem JE : J * E F = (3 : ℝ) • J :=
  (entry_J _ F.symD 3 (fun i => by rw [F.three_missing]; norm_num)).2

include F in
theorem cN : c N q * N = shift q := by
  have hn : 0 < N := by have := F.order; omega
  exact div_mul_cancel₀ _ (by positivity)

include F in
theorem shift_identity : 1 - 2 * ((q : ℝ) + 1) * c N q + c N q ^ 2 * N = 0 := by
  have hn : 0 < N := by have := F.order; omega
  have hq : (4 : ℝ) ≤ q := by exact_mod_cast F.hq
  have e : (N : ℝ) = (q : ℝ)^2 + q + 4 := by exact_mod_cast F.order
  apply mul_right_cancel₀ (show (N : ℝ) ≠ 0 by positivity)
  have t := Real.sq_sqrt (show (0 : ℝ) ≤ q - 3 by linarith)
  calc
    _ = (N : ℝ) - 2 * (q + 1) * (c N q * N) + (c N q * N)^2 := by ring
    _ = _ := by rw [F.cN, e]; unfold shift; linarith

theorem squareB : B F * B F = (q : ℝ) • (1 : Mat) - E F := by
  unfold B
  rw [sub_mul, mul_sub, mul_sub, squareA, Matrix.mul_smul, (AJ F).1,
    Matrix.smul_mul, (AJ F).2, Matrix.smul_mul, Matrix.mul_smul, J_square]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (J i j) * F.shift_identity

theorem hermitian : (B F).IsHermitian := by
  ext i j
  simp only [B, A, entry, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply,
    J, Matrix.smul_apply, smul_eq_mul, star_trivial]
  rw [if_congr F.symm rfl rfl]

theorem support (i : V) :
    -3 ≤ (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ∧
      (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ≤ 3 := by
  let v : V → ℝ := ((hermitian F).eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro h
    apply (hermitian F).eigenvectorBasis.orthonormal.ne_zero i
    exact WithLp.ofLp_injective 2 h
  have ev : Module.End.HasEigenvector (Matrix.toLin' (B F * B F))
      ((hermitian F).eigenvalues i ^ 2) v := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    unfold v
    rw [(hermitian F).mulVec_eigenvectorBasis, Matrix.mulVec_smul,
      (hermitian F).mulVec_eigenvectorBasis, smul_smul, pow_two]
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_of_hasEigenvector ev)
  have dn : k ∉ F.D k := fun h => (F.memD.mp h).1 rfl
  have off : ∀ j ∈ univ.erase k, ‖(B F * B F) k j‖ = if j ∈ F.D k then (1 : ℝ) else 0 := by
    intro j hj
    have ne := (mem_erase.mp hj).1
    rw [squareB]
    simp [ne.symm, E, entry, apply_ite norm]
  have sub : F.D k ⊆ univ.erase k := fun z hz => mem_erase.mpr ⟨(F.memD.mp hz).1, mem_univ _⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sum_congr rfl off, sum_boole,
    filter_mem_eq_inter, inter_eq_right.mpr sub, F.three_missing, squareB] at hk
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    E, entry, Matrix.of_apply, if_neg dn, sub_zero, abs_le] at hk
  norm_num at hk
  constructor <;> linarith

theorem traceJ : (J (N := N)).trace = (N : ℝ) := by simp [Matrix.trace, J]

theorem traceA : (A F).trace = 0 := by
  simp [Matrix.trace, A, entry, F.loopless]

theorem traceAE : (A F * E F).trace = N := by
  have h (x) : (A F * E F) x x = 1 := by
    unfold A E
    rw [entry_mul _ _ F.symD]
    change ((F.M x).card : ℝ) = _
    rw [(F.matching x).1, Nat.cast_one]
  simp [Matrix.trace, h]

theorem traceAEE :
    0 ≤ (A F * E F * E F).trace ∧ (A F * E F * E F).trace ≤ 2 * N := by
  have val (i) : (E F * (A F * E F)) i i =
      ((∑ y ∈ F.D i, (F.red y ∩ F.D i).card : ℕ) : ℝ) := by
    unfold E A
    rw [row_mul, Nat.cast_sum]
    exact sum_congr rfl fun y _ => entry_mul _ _ F.symD y i
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply, val]
  constructor
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := sum_le_sum (s := (univ : Finset V))
    (f := fun i => ((∑ y ∈ F.D i, (F.red y ∩ F.D i).card : ℕ) : ℝ))
    (g := fun _ => 2) fun i _ => by exact_mod_cast F.defect_edges i
  simpa [mul_comm] using h

def moment (a b t : ℝ) (X Y : Mat) : ℝ :=
  a * X.trace + b * (X * Y).trace + t * (X * Y * Y).trace

theorem moment_eq (a b t : ℝ) :
    moment a b t F.B F.E =
      b * N + t * (F.A * F.E * F.E).trace - (a + 3*b + 9*t) * shift q := by
  unfold moment B
  rw [sub_mul, sub_mul, Matrix.smul_mul, JE, Matrix.smul_mul, Matrix.smul_mul, JE]
  simp only [Matrix.trace_sub, Matrix.trace_smul, traceJ, traceA, traceAE, smul_eq_mul]
  rw [← F.cN]
  ring

def poly (q a b t x : ℝ) : ℝ :=
  a*x + b*(x*(q-x^2)) + t*(x*(q-x^2)*(q-x^2))

theorem sum_poly (a b t : ℝ) :
    moment a b t (B F) (E F) = ∑ i, poly q a b t ((hermitian F).eigenvalues i) := by
  let U := (hermitian F).eigenvectorUnitary
  let φ := conjStarAlgAut ℝ Mat (star U)
  have inv (X : Mat) : (φ X).trace = X.trace := by
    unfold φ
    rw [conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, U.property.2, one_mul]
  have lhs : φ (B F) = Matrix.diagonal (hermitian F).eigenvalues := by
    simpa [φ, U, Function.comp_def] using (hermitian F).conjStarAlgAut_star_eigenvectorUnitary
  have rhs : φ (E F) = Matrix.diagonal (fun i => (q : ℝ) - (hermitian F).eigenvalues i ^ 2) := by
    have e : E F = (q : ℝ) • (1 : Mat) - B F * B F := by rw [squareB, sub_sub_cancel]
    rw [e, map_sub, map_smul, map_mul, lhs, map_one, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    simp [pow_two]
  unfold moment poly
  rw [← inv (B F), ← inv (B F * E F), ← inv (B F * E F * E F)]
  simp only [map_mul, lhs, rhs, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    sum_add_distrib, mul_sum]

theorem poly_sq (q a b t x : ℝ) :
    poly q a b t x ^ 2 = (q - (q - x^2)) * (a + b*(q-x^2) + t*(q-x^2)^2)^2 := by
  unfold poly
  ring

/-- If each absolute value is within e of R, the negative trace lies
within Ne of an even multiple of R. -/
theorem sign_count (m : ℕ) (R e : ℝ) (he : 0 ≤ e) (hr : e < R) (f : V → ℝ)
    (bounds : ∀ i, (R-e)^2 ≤ f i ^ 2 ∧ f i ^ 2 ≤ (R+e)^2)
    (lo : (2 * (m : ℝ) - 2) * R + N * e < -(∑ i, f i))
    (hi : -(∑ i, f i) < (2 * (m : ℝ)) * R - N * e)
    (even : Even N) : False := by
  let S := univ.filter fun i => 0 ≤ f i
  have lower := sum_le_sum (s := univ) (f := fun i =>
    (if 0 ≤ f i then 2*R else 0) - (R+e)) (g := f) fun i _ => by
      obtain ⟨hl, hu⟩ := bounds i
      split <;> nlinarith
  have upper := sum_le_sum (s := univ) (f := f) (g := fun i =>
    (if 0 ≤ f i then 2*R else 0) - (R-e)) fun i _ => by
      obtain ⟨hl, hu⟩ := bounds i
      split <;> nlinarith
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ] at lower upper
  simp only [nsmul_eq_mul, Fintype.card_fin] at lower upper
  have hp := he.trans_lt hr
  have h₁ : 2 * (S.card : ℝ) + 2 * m < N + 2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold S
    linarith
  have h₂ : (N : ℝ) < 2 * S.card + 2 * m := by
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold S
    linarith
  have : 2 * S.card + 2 * m < N + 2 := by exact_mod_cast h₁
  have : N < 2 * S.card + 2 * m := by exact_mod_cast h₂
  obtain ⟨k,hk⟩ := even
  omega

theorem exclude (m : ℕ) (a b t R e : ℝ) (he : 0 ≤ e) (hr : e < R)
    (bounds : ∀ d : ℝ, -3 ≤ d → d ≤ 3 →
      (R-e)^2 ≤ (q-d)*(a+b*d+t*d^2)^2 ∧ (q-d)*(a+b*d+t*d^2)^2 ≤ (R+e)^2)
    (lo : (2 * (m : ℝ) - 2) * R + N * e < -moment a b t F.B F.E)
    (hi : -moment a b t F.B F.E < (2 * (m : ℝ)) * R - N * e) : False := by
  rw [F.sum_poly] at lo hi
  refine sign_count m R e he hr _ (fun i => ?_) lo hi ?_
  · rw [poly_sq]
    exact bounds _ (F.support i).1 (F.support i).2
  obtain ⟨u,hu⟩ := F.even
  rw [F.order, hu]
  exact ⟨2*u^2 + u + 2, by ring⟩

/-- The worst absolute error is attained at Q = 56, d = 3. The lower
endpoint there suffices because the three error terms have degree at
most three in Q, while the central magnitude grows as Q³. -/
theorem taylor_bounds (Q r E : ℝ) (hq : 56 ≤ Q) (hr : r^2 = Q)
    (base : (8*56^3-E)^2 ≤ (56-3)*56*(8*56^2+4*56*3+3*3^2)^2)
    (d : ℝ) (hd : -3 ≤ d) (hu : d ≤ 3) :
    (8*Q^3 - E)^2 ≤ (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ∧
    (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ≤ (8*Q^3 + E)^2 := by
  have pos : 0 ≤ Q := by linarith
  have e : (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 =
      64*Q^6 - 40*Q^3*d^3 - 15*Q^2*d^4 - 9*Q*d^5 := by
    rw [show r*(8*Q^2)+r*(4*Q)*d+r*3*d^2 = r*(8*Q^2+4*Q*d+3*d^2) by ring,
      mul_pow, hr]
    ring
  have power (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
      -(c * 3^n) ≤ c*d^n ∧ c*d^n ≤ c * 3^n := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hc, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hd,hu⟩) _) hc
  have a := power 3 (40*Q^3) (by positivity)
  have b := power 4 (15*Q^2) (by positivity)
  have c := power 5 (9*Q) (by positivity)
  have margin : 1080*Q^3 + 1215*Q^2 + 2187*Q + E^2 ≤ 16*E*Q^3 := by
    have low : (0 : ℝ) ≤ 56 := by norm_num
    linarith only [mul_le_mul_of_nonneg_right base (pow_nonneg pos 3),
      mul_le_mul_of_nonneg_right hq (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ low hq 2) pos,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ low hq 3) (sq_nonneg E)]
  rw [e]
  constructor <;> linarith only [a,b,c,margin,sq_nonneg E]

theorem endpoint_error :
    let E := 8*56^3 - Real.sqrt ((56-3)*56*(8*56^2+4*56*3+3*3^2)^2)
    68 < E ∧ E < 69 ∧ (8*56^3-E)^2 = (56-3)*56*(8*56^2+4*56*3+3*3^2)^2 := by
  let v : ℝ := (56-3)*56*(8*56^2+4*56*3+3*3^2)^2
  have h := Real.sq_sqrt (show 0 ≤ v by unfold v; norm_num)
  have hn := Real.sqrt_nonneg v
  unfold v at h hn
  dsimp only
  refine ⟨?_, ?_, by rw [sub_sub_cancel, h]⟩ <;> nlinarith

set_option maxHeartbeats 800000 in
/-- Write z = 4m. The missing intervals around (z ± 2)² give strict
margins on both sides, even after charging 69 per eigenvalue. -/
theorem band_margins (z r s L : ℝ) (hr : 7 ≤ r) (hz : 8 ≤ z)
    (low : (z-2)^2 + 20 ≤ r^2) (high : r^2 + 20 ≤ (z+2)^2)
    (hs : 0 ≤ s) (hsq : s^2 = r^2 - 3)
    (hl : 0 ≤ L) (hL : L ≤ 2*(r^4 + r^2 + 4)) :
    let T := (r*(8*(r^2)^2) + 3*(r*(4*r^2)) + 9*(r*3))*(r^2 + 1 - s)
      - r*(4*r^2)*(r^4 + r^2 + 4) - r*3*L
    (z/2-2)*(8*(r^2)^3) + (r^4 + r^2 + 4)*69 < T ∧
      T < z/2*(8*(r^2)^3) - (r^4 + r^2 + 4)*69 := by
  dsimp only
  have pos : 0 ≤ r-7 := by linarith
  have rp : 0 < r := by linarith
  have sp : 0 ≤ 8*r^4 + 12*r^2 + 27 := by positivity
  constructor
  · have u := mul_le_mul_of_nonneg_left
      (show r*s ≤ r^2-1 by nlinarith only [hsq, sq_nonneg (r-s)]) sp
    have v := mul_le_mul_of_nonneg_right
      (show r*(z-2) ≤ r^2-10 by linarith only [low,sq_nonneg (r-(z-2))])
      (show 0 ≤ 4*r^5 by positivity)
    have w := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3*r by positivity)
    have p : 0 < 50*(r-7)^5 + 1677*(r-7)^4 + 22473*(r-7)^3 +
        150311*(r-7)^2 + 501420*(r-7) + 666564 := by positivity
    linarith only [u,v,w,p]
  have rz : r^2 + 8 ≤ r*(z+2) := by
    have b := mul_le_mul_of_nonneg_left high (sq_nonneg r)
    by_contra! h
    have w := mul_pos (sub_pos.mpr h) (show 0 < r^2 + 8 + r*(z+2) by positivity)
    nlinarith only [b,w,hr]
  have u := mul_le_mul_of_nonneg_left
    (show r^2-3 ≤ r*s by nlinarith [mul_nonneg hs (show 0 ≤ r-s by nlinarith)]) sp
  have v := mul_le_mul_of_nonneg_right rz (show 0 ≤ 4*r^5 by positivity)
  have w : 0 ≤ r*3*L := by positivity
  have p : 0 < 16*(r-7)^5 + 479*(r-7)^4 + 5549*(r-7)^3 +
      30505*(r-7)^2 + 76448*(r-7) + 62174 := by positivity
  linarith only [u,v,w,p]

include F in
theorem band (m : ℕ) (hm : 2 ≤ m)
    (hlo : (4*m-2)^2 + 20 ≤ q) (hhi : q ≤ (4*m+2)^2 - 20) : False := by
  let r := Real.sqrt q
  let s := Real.sqrt (q - 3 : ℝ)
  let z : ℝ := 4*m
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : 8 ≤ z := by unfold z; linarith
  have low : (z-2)^2 + 20 ≤ (q : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hlo
    push_cast [Nat.cast_sub (show 2 ≤ 4*m by omega)] at h
    exact h
  have hq : (56 : ℝ) ≤ q := by nlinarith
  have high : (q : ℝ) + 20 ≤ (z+2)^2 := by
    have : q + 20 ≤ (4*m+2)^2 := by omega
    unfold z
    exact_mod_cast this
  have rr : r^2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 7 ≤ r := by nlinarith
  have ss : s^2 = r^2 - 3 := by rw [rr]; exact Real.sq_sqrt (by linarith)
  have order : (N : ℝ) = r^4 + r^2 + 4 := by
    have : (N : ℝ) = (q : ℝ)^2 + q + 4 := by exact_mod_cast F.order
    rw [show r^4 = (r^2)^2 by ring, rr, this]
  obtain ⟨hl,hu⟩ := F.traceAEE
  rw [order] at hu
  rw [← rr] at low high
  have margins := band_margins z r s _ hr hz low high (Real.sqrt_nonneg _) ss hl hu
  have large : 69 < 8*(q : ℝ)^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 56) hq 3
    linarith
  apply F.exclude m (r*(8*q^2)) (r*(4*q)) (r*3) (8*q^3) 69 (by norm_num) large
    (taylor_bounds q r 69 hq rr (by norm_num))
  all_goals
    rw [F.moment_eq, order, rr]
    dsimp only [shift]
    dsimp only [z, s] at margins
    rw [rr] at margins
    linarith only [margins]

/-- Adjust the constant coefficient so the interior extrema occur at
±3/2. For Q ≥ 6 the minimum is at 3 and the maximum is at 3/2. -/
theorem small_bounds (Q d : ℝ) (hq : 6 ≤ Q) (hd : -3 ≤ d) (hu : d ≤ 3) :
    (Q-3)*(32*Q^2+48*Q-27)^2 ≤ (Q-d)*(32*Q^2-135+16*Q*d+12*d^2)^2 ∧
    (Q-d)*(32*Q^2-135+16*Q*d+12*d^2)^2 ≤ (Q-3/2)*(32*Q^2+24*Q-108)^2 := by
  have low : 0 ≤ d+3 := by linarith
  constructor
  · have u : 0 ≤ 240*Q + 144*d := by linarith
    have v : 0 ≤ 1080*Q - 1944*d := by linarith
    have h := mul_nonneg (show 0 ≤ 3-d by linarith)
      (show 0 ≤ 160*Q^2*(2*d+3)^2 +
        (d+3)*((240*Q+144*d)*d^2 + (1080*Q-1944*d)) + 729 by positivity)
    linarith only [h]
  have u := mul_nonneg low (show 0 ≤ 160*Q^2 + 36*d^2 - 567 - 1080 by nlinarith)
  have v := mul_nonneg (sq_nonneg (2*d+3)) (show 0 ≤ 15*Q-90 by linarith)
  have h := mul_nonneg (sq_nonneg (2*d-3))
    (show 0 ≤ (d+3)*(160*Q^2+36*d^2-567) + 15*(2*d+3)^2*Q - 243 by
      linarith only [u,v,sq_nonneg (d+3)])
  linarith only [h]

/-- Rounding the two extrema outwards and enclosing √(q-3) between
consecutive hundredths leaves only rational inequalities. -/
theorem small (q m : ℕ) (R e s : ℝ) (hq : 6 ≤ q) (heven : Even q)
    (check :
      let Q := (q : ℝ)
      let n := Q^2+Q+4
      let c := 32*Q^2+48*Q-27
      0 ≤ e ∧ e < R ∧ 0 ≤ s ∧ (s/100)^2 ≤ Q-3 ∧ Q-3 ≤ ((s+1)/100)^2 ∧
      (R-e)^2 ≤ (Q-3)*c^2 ∧ (Q-3/2)*(32*Q^2+24*Q-108)^2 ≤ (R+e)^2 ∧
      (2*(m : ℝ)-2)*R + n*e < c*(Q+1-(s+1)/100) - 16*Q*n - 24*n ∧
      c*(Q+1-s/100) - 16*Q*n < 2*(m : ℝ)*R - n*e) :
    C4BookGraph (q^2+q+4) (q^2-q+2) → False := by
  intro G
  let H := ofBook (by omega) heven G
  dsimp only at check
  obtain ⟨he,hr,hs,ls,us,lb,ub,lo,hi⟩ := check
  have h : (6 : ℝ) ≤ q := by exact_mod_cast hq
  have eq := Real.sq_sqrt (show (0 : ℝ) ≤ q-3 by linarith)
  have hn := Real.sqrt_nonneg (q-3 : ℝ)
  have c : 0 ≤ 32*(q : ℝ)^2+48*q-27 := by nlinarith
  have l := mul_le_mul_of_nonneg_left
    (show s/100 ≤ Real.sqrt (q-3) by nlinarith only [eq,hn,hs,ls]) c
  have u := mul_le_mul_of_nonneg_left
    (show Real.sqrt (q-3) ≤ (s+1)/100 by nlinarith only [eq,hn,hs,us]) c
  obtain ⟨hl,hu⟩ := H.traceAEE
  push_cast at hu
  apply H.exclude m (32*q^2-135) (16*q) 12 R e he hr
  · intro d hd hu
    obtain ⟨a,b⟩ := small_bounds q d h hd hu
    exact ⟨lb.trans a,b.trans ub⟩
  · rw [H.moment_eq]
    unfold shift
    push_cast
    linarith only [u,hu,lo]
  rw [H.moment_eq]
  unfold shift
  push_cast
  linarith only [l,hl,hi]

end
end Graph
end EvenT2

theorem r_c4_book_even_t2_band_le (m q : ℕ) (hm : 2 ≤ m) (heven : Even q)
    (hlo : (4 * m - 2)^2 + 20 ≤ q) (hhi : q ≤ (4 * m + 2)^2 - 20) :
    C4BookGraph (q^2 + q + 4) (q^2 - q + 2) → False :=
  fun G => (EvenT2.ofBook (by omega) heven G).band m hm hlo hhi

section
open EvenT2.Graph

theorem r_c4_b32_le_46 : C4BookGraph 46 32 → False :=
  small 6 1 2484 37 173 (by decide) (by decide) (by norm_num)

theorem r_c4_b58_le_76 : C4BookGraph 76 58 → False :=
  small 8 1 5406 30 223 (by decide) (by decide) (by norm_num)

theorem r_c4_b92_le_114 : C4BookGraph 114 92 → False :=
  small 10 1 9689 26 264 (by decide) (by decide) (by norm_num)

theorem r_c4_b134_le_160 : C4BookGraph 160 134 → False :=
  small 12 1 15493 22 300 (by decide) (by decide) (by norm_num)

theorem r_c4_b184_le_214 : C4BookGraph 214 184 → False :=
  small 14 1 22961 20 331 (by decide) (by decide) (by norm_num)

theorem r_c4_b242_le_276 : C4BookGraph 276 242 → False :=
  small 16 1 32227 19 360 (by decide) (by decide) (by norm_num)

theorem r_c4_b308_le_346 : C4BookGraph 346 308 → False :=
  small 18 1 43414 18 387 (by decide) (by decide) (by norm_num)

theorem r_c4_b382_le_424 : C4BookGraph 424 382 → False :=
  small 20 1 56638 17 412 (by decide) (by decide) (by norm_num)

theorem r_c4_b464_le_510 : C4BookGraph 510 464 → False :=
  small 22 1 72011 16 435 (by decide) (by decide) (by norm_num)

theorem r_c4_b554_le_604 : C4BookGraph 604 554 → False :=
  small 24 1 89636 15 458 (by decide) (by decide) (by norm_num)

theorem r_c4_b1124_le_1194 : C4BookGraph 1194 1124 → False :=
  small 34 2 214911 13 556 (by decide) (by decide) (by norm_num)

theorem r_c4_b1262_le_1336 : C4BookGraph 1336 1262 → False :=
  small 36 2 248022 12 574 (by decide) (by decide) (by norm_num)

theorem r_c4_b1408_le_1486 : C4BookGraph 1486 1408 → False :=
  small 38 2 284013 12 591 (by decide) (by decide) (by norm_num)

theorem r_c4_b1562_le_1644 : C4BookGraph 1644 1562 → False :=
  small 40 2 322963 12 608 (by decide) (by decide) (by norm_num)

theorem r_c4_b1724_le_1810 : C4BookGraph 1810 1724 → False :=
  small 42 2 364949 12 624 (by decide) (by decide) (by norm_num)

theorem r_c4_b1894_le_1984 : C4BookGraph 1984 1894 → False :=
  small 44 2 410047 11 640 (by decide) (by decide) (by norm_num)

theorem r_c4_b2072_le_2166 : C4BookGraph 2166 2072 → False :=
  small 46 2 458329 11 655 (by decide) (by decide) (by norm_num)

theorem r_c4_b2258_le_2356 : C4BookGraph 2356 2258 → False :=
  small 48 2 509867 11 670 (by decide) (by decide) (by norm_num)

theorem r_c4_b2452_le_2554 : C4BookGraph 2554 2452 → False :=
  small 50 2 564730 11 685 (by decide) (by decide) (by norm_num)

theorem r_c4_b2654_le_2760 : C4BookGraph 2760 2654 → False :=
  small 52 2 622989 10 700 (by decide) (by decide) (by norm_num)

theorem r_c4_b2864_le_2974 : C4BookGraph 2974 2864 → False :=
  small 54 2 684708 10 714 (by decide) (by decide) (by norm_num)

end

theorem r_c4_book_pow4_t2_le (b : ℕ) (hb : 2 ≤ b) :
    C4BookGraph ((4^b)^2 + 4^b + 4) ((4^b)^2 - 4^b + 2) → False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  by_cases hk : k = 0
  · subst k
    exact r_c4_b242_le_276
  have hm : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  have eq : 4^(2+k) = (4*2^k)^2 := by
    rw [pow_add, mul_pow, ← pow_mul, mul_comm k, pow_mul]
    norm_num
  apply r_c4_book_even_t2_band_le (2^k) _ hm
  · rw [eq]
    exact ⟨8*(2^k)^2, by ring⟩
  · rw [eq]
    have h : 4*2^k-2+2 = 4*2^k := by omega
    nlinarith
  · rw [eq]
    apply Nat.le_sub_of_add_le
    nlinarith

theorem r_c4_b4034_le_4164 : C4BookGraph 4164 4034 → False :=
  r_c4_book_pow4_t2_le 3 (by decide)

namespace EvenT2

open scoped Classical in
/-- Indices k < n whose even parameter q = 2k belongs to a band. -/
noncomputable def indices (n : ℕ) : Finset ℕ :=
  (range n).filter fun k => ∃ m : ℕ, 2 ≤ m ∧
    (4*m-2)^2 + 20 ≤ 2*k ∧ 2*k ≤ (4*m+2)^2 - 20

theorem mem_indices {k n : ℕ} : k ∈ indices n ↔ k < n ∧
    ∃ m : ℕ, 2 ≤ m ∧ (4*m-2)^2 + 20 ≤ 2*k ∧ 2*k ≤ (4*m+2)^2 - 20 := by
  simp [indices]

theorem bound_of_mem_indices {k n : ℕ} (h : k ∈ indices n) :
    C4BookGraph ((2*k)^2 + 2*k + 4) ((2*k)^2 - 2*k + 2) → False := by
  obtain ⟨_,m,hm,lo,hi⟩ := mem_indices.mp h
  exact r_c4_book_even_t2_band_le m _ hm (even_two_mul k) lo hi

open scoped Classical in
private theorem mono_indices : Monotone indices :=
  fun _ _ h => filter_subset_filter _ (range_mono h)

private def start (m : ℕ) := 8*m*(m-1)+12

private theorem start_mono : Monotone start := by
  intro i j h
  unfold start
  gcongr

private theorem start_step (m : ℕ) (hm : 2 ≤ m) :
    start (m+1) = start m + 16*m := by
  unfold start
  rw [Nat.add_sub_cancel]
  have h : m-1+1 = m := by omega
  nlinarith [congrArg (fun x : ℕ => m*x) h]

/-- Only the 19 indices strictly within 10 of the next square divided
by two can be missed between the starts of consecutive bands. -/
private theorem count_start (m : ℕ) (hm : 2 ≤ m) :
    start m ≤ (indices (start m)).card + 19*m := by
  induction m, hm using Nat.le_induction with
  | base => unfold start; omega
  | succ m hm ih =>
    have step := start_step m hm
    have sub : Ico (start m) (start (m+1)-19) ⊆
        indices (start (m+1)) \ indices (start m) := by
      intro k hk
      obtain ⟨a,b⟩ := mem_Ico.mp hk
      rw [mem_sdiff, mem_indices, mem_indices]
      refine ⟨⟨by omega, m, hm, ?_, ?_⟩, fun h => (not_lt_of_ge a) h.1⟩
      · have e : (4*m-2)^2 + 20 = 2*start m := by
          unfold start
          have h : 4*m-2+2 = 4*m := by omega
          have h' : m-1+1 = m := by omega
          nlinarith [congrArg (fun x : ℕ => x^2) h, congrArg (fun x : ℕ => m*x) h']
        omega
      · apply Nat.le_sub_of_add_le
        unfold start at b
        rw [Nat.add_sub_cancel] at b
        have : k+19 < 8*(m+1)*m+12 := by omega
        nlinarith
    have c := card_le_card sub
    have incl : indices (start m) ⊆ indices (start (m+1)) :=
      mono_indices (start_mono (Nat.le_succ m))
    rw [Nat.card_Ico, card_sdiff_of_subset incl] at c
    have := card_le_card incl
    omega

end EvenT2

open Filter Topology EvenT2 in
/-- The selected indices have natural density one among the even parameters. -/
theorem r_c4_book_even_t2_density :
    Tendsto (fun n : ℕ => ((indices n).card : ℝ) / n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨u,hu⟩ := exists_nat_gt (9 / ε)
  refine ⟨start (u+2), fun n hn => ?_⟩
  have ex : ∃ j, n < start (j+1) := by
    refine ⟨n, ?_⟩
    unfold start
    rw [Nat.add_sub_cancel]
    nlinarith
  let m := Nat.find ex
  have hi : n < start (m+1) := Nat.find_spec ex
  have mu : u+2 ≤ m := le_of_not_gt fun h =>
    (not_lt_of_ge ((start_mono (Nat.succ_le_of_lt h)).trans hn)) hi
  have hm : 2 ≤ m := by omega
  have lo : start m ≤ n := by
    have h := Nat.find_min ex (show m-1 < m by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact le_of_not_gt h
  have l := count_start m hm
  have a := card_le_card (mono_indices lo)
  rw [start_step m hm] at hi
  have ub : ((indices n).card : ℝ) ≤ n := by
    exact_mod_cast (show (indices n).card ≤ n by
      simpa using card_le_card (show indices n ⊆ range n from fun k hk =>
        mem_range.mpr (mem_indices.mp hk).1))
  have lb : (n : ℝ) ≤ (indices n).card + 35*(m : ℝ) := by
    exact_mod_cast (show n ≤ (indices n).card + 35*m by omega)
  have g : 4*(m : ℝ)^2 ≤ n := by
    unfold start at lo
    have h : m ≤ 2*(m-1) := by omega
    exact_mod_cast (show 4*m^2 ≤ n by nlinarith [Nat.mul_le_mul_left m h])
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) g
  have ue : 9 < m*ε := (div_lt_iff₀ he).mp
    (hu.trans_le (by exact_mod_cast (show u ≤ m by omega)))
  have err : 35*(m : ℝ) < n*ε := by
    linarith only [mp, mul_lt_mul_of_pos_right ue mp, mul_le_mul_of_nonneg_right g he.le]
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ np]
    linarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ np]
  linarith [mul_pos np he]

