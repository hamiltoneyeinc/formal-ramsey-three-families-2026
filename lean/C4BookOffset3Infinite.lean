import C4BookOffset2And4Infinite

/-!
# Quadrilaterals versus books at offset three

Odd order and odd degree already exclude every even parameter from six
onwards. Independently, the missed graph of degree four gives a spectral
obstruction on bands between consecutive odd sign counts. The bands
occupy half of the even parameters and a quarter of all parameters.
-/

open Finset

/-- The degree sum would be odd. -/
theorem r_c4_book_even_t3_le (q : ℕ) (heven : Even q) (hq : 6 ≤ q) :
    C4BookGraph (q^2 + q + 5) (q^2 - q + 3) → False :=
  r_c4_book_even_parity_le q 3 heven (by omega) (by decide) (by decide) (by omega)

/-- Every power of two from eight onwards satisfies the bound. -/
theorem r_c4_book_pow2_t3_le (a : ℕ) (ha : 3 ≤ a) :
    C4BookGraph ((2^a)^2 + 2^a + 5) ((2^a)^2 - 2^a + 3) → False :=
  r_c4_book_even_t3_le _ (even_two.pow_of_ne_zero (by omega))
    (le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) ha))

namespace EvenT3

structure Graph (N q : ℕ) extends C4BookGraph N (q^2 - q + 3) where
  order : N = q^2 + q + 5
  hq : 8 ≤ q
  even : Even q
  degree : ∀ x, (red x).card = q + 1

variable {N q : ℕ}

def ofBook (hq : 8 ≤ q) (even : Even q) (G : C4BookGraph (q^2 + q + 5) (q^2 - q + 3)) :
    Graph (q^2 + q + 5) q where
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

theorem symD {x z} : z ∈ G.D x ↔ x ∈ G.D z := OddBooks.miss_symm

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

include G in
theorem order_real : (N : ℝ) = (q : ℝ)^2 + q + 5 := by exact_mod_cast G.order

theorem missing (x) : (G.D x).card = 4 := by
  have h := G.second x univ
  simp only [inter_univ, mem_univ, if_true, card_univ, Fintype.card_fin] at h
  rw [sum_const_nat (fun y _ => G.degree y), G.degree] at h
  nlinarith [G.order]

/-- Every vertex in M y sends at least one edge to Q x, and every vertex
in Q x receives at most one by the quadrilateral condition. -/
theorem transport_bound {x y} (hy : y ∈ G.red x) (ht : y ∉ G.M x) :
    (G.M y).card ≤ (G.Q x).card := by
  calc
    _ = ∑ _z ∈ G.M y, 1 := by simp
    _ ≤ ∑ z ∈ G.M y, (G.red z ∩ G.Q x).card := by
      apply sum_le_sum
      intro z hz
      have tr := G.transport hy ht hz
      rw [G.degree, G.degree, inter_comm] at tr
      omega
    _ = ∑ w ∈ G.Q x, (G.red w ∩ G.M y).card := G.exchange _ _
    _ ≤ ∑ _w ∈ G.Q x, 1 := by
      apply sum_le_sum
      intro w hw
      have ne : w ≠ y := by rintro rfl; exact (mem_sdiff.mp hw).2 hy
      exact (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)).trans (G.c4 ne)
    _ = _ := by simp

def core := univ.filter fun x => (G.M x).card = 3
def hitsCore (x) := (G.red x ∩ G.core).card

theorem core_iff {x} : x ∈ G.core ↔ (G.M x).card = 3 := by simp [core]

theorem m_eq (x) : (G.M x).card = 1 + if x ∈ G.core then 2 else 0 := by
  have split := G.splitD x
  rw [G.missing] at split
  obtain ⟨k,hk⟩ := G.m_parity x
  rw [G.degree] at hk
  obtain ⟨u,hu⟩ := G.even
  simp only [G.core_iff]
  split <;> omega

theorem core_isolation {x} (hx : x ∈ G.core) : G.red x ∩ G.core ⊆ G.M x := by
  intro y hy
  obtain ⟨a,c⟩ := mem_inter.mp hy
  by_contra ht
  have h := G.transport_bound a ht
  have e := G.splitD x
  rw [G.missing, G.core_iff.mp hx] at e
  rw [G.core_iff.mp c] at h
  omega

/-- Cauchy–Schwarz on the complement of the vertices with three red misses. -/
theorem core_cs :
    (G.core.card : ℝ)^2 - (4*q + 1) * G.core.card ≤ (N : ℝ) * q := by
  have cap (x) (hx : x ∈ G.core) : G.hitsCore x ≤ 3 := by
    exact (card_le_card (G.core_isolation hx)).trans (G.core_iff.mp hx).le
  have first : (∑ x, G.hitsCore x) = G.core.card * (q + 1) := by
    unfold hitsCore
    rw [G.exchange]
    simp [G.degree]
  have second : (∑ x, G.hitsCore x ^ 2) =
      ∑ y ∈ G.core, ∑ x ∈ G.red y, G.hitsCore x := by
    calc
      _ = ∑ x, ∑ _y ∈ G.red x ∩ G.core, G.hitsCore x := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, hitsCore, sq]
      _ = _ := sum_comm' fun x y => by
        simp only [mem_univ, true_and, mem_inter, G.symm (x := x) (y := y)]
  have l : G.core.card * (q + 1 - 3) ≤ ∑ x ∈ G.coreᶜ, G.hitsCore x := by
    have u := sum_le_sum (s := G.core) (g := fun _ => 3) cap
    rw [sum_const, smul_eq_mul] at u
    rw [← sum_add_sum_compl G.core] at first
    rw [Nat.mul_sub]
    omega
  have u : (∑ x ∈ G.coreᶜ, G.hitsCore x ^ 2) ≤ G.core.card * (G.core.card + q) := by
    have h := sum_le_sum (s := G.core)
      (f := fun y => ∑ x ∈ G.red y, G.hitsCore x)
      (g := fun y => G.hitsCore y ^ 2 + (G.core.card + q)) fun y hy => by
        have v := G.second y G.core
        rw [if_pos hy, if_pos hy, G.degree] at v
        unfold hitsCore at *
        omega
    rw [← second, sum_add_distrib, sum_const, smul_eq_mul, ← sum_add_sum_compl G.core] at h
    omega
  have cs := sq_sum_le_card_mul_sum_sq (s := G.coreᶜ) (f := G.hitsCore)
  rw [Nat.cast_id, card_compl, Fintype.card_fin] at cs
  have bound := (Nat.pow_le_pow_left l 2).trans (cs.trans (Nat.mul_le_mul_left _ u))
  have sub : G.core.card ≤ N := by simpa using card_le_univ G.core
  have hc := (Nat.cast_le (α := ℝ)).mpr bound
  have ha : 2 ≤ q := by have := G.hq; omega
  push_cast [Nat.cast_sub sub, Nat.cast_sub ha] at hc
  rcases Nat.eq_zero_or_pos G.core.card with hz | hp
  · simp [hz]
    positivity
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < G.core.card by exact_mod_cast hp)
  rw [G.order_real] at hc ⊢
  linarith only [hc]

variable (F : Graph N q)

/-- Both ends of any red edge inside D lie in Q, which has at most three vertices. -/
theorem defect_edges (i) :
    (∑ y ∈ F.D i, (F.red y ∩ F.D i).card) ≤ 6 := by
  have h := sum_le_sum (s := F.D i) (f := fun y => (F.red y ∩ F.D i).card)
    (g := fun y => if y ∈ F.Q i then (F.Q i).card - 1 else 0) fun y hy => by
      have sub : F.red y ∩ F.D i ⊆ (F.Q i).erase y := fun z hz => by
        obtain ⟨a,b⟩ := mem_inter.mp hz
        exact mem_erase.mpr ⟨F.red_ne a, mem_sdiff.mpr ⟨b, fun c => F.no_common hy c a⟩⟩
      split
      · rename_i hq
        have := card_le_card sub
        rwa [card_erase_of_mem hq] at this
      · rename_i hq
        apply Nat.le_zero.mpr
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨a,b⟩ := mem_inter.mp hz
        exact hq (mem_sdiff.mpr ⟨hy, fun c => F.no_common b c (F.symm.mp a)⟩)
  have sub : F.Q i ⊆ F.D i := sdiff_subset
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, smul_eq_mul] at h
  have split := F.splitD i
  rw [F.m_eq, F.missing] at split
  have hq : (F.Q i).card ≤ 3 := by split at split <;> omega
  exact h.trans (Nat.mul_le_mul hq (by omega : (F.Q i).card - 1 ≤ 2))

open EvenT2.Graph (entry J entry_mul row_mul entry_J J_square traceJ
  moment poly poly_sq)
open Matrix Unitary

noncomputable section

local notation "V" => Fin N
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

def shift (q : ℕ) : ℝ := q + 1 - Real.sqrt (q - 4)
def c (N q : ℕ) : ℝ := shift q / N

def A := entry F.red
def E := entry F.D
def B := A F - c N q • J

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

theorem AJ : A F * J = ((q : ℝ) + 1) • J ∧ J * A F = ((q : ℝ) + 1) • J :=
  entry_J _ F.symm _ (fun i => by simp [F.degree])

theorem JE : J * E F = (4 : ℝ) • J :=
  (entry_J _ F.symD _ (fun i => by simp [F.missing])).2

include F in
theorem cN : c N q * N = shift q := by
  have hn : 0 < N := by have := F.order; omega
  exact div_mul_cancel₀ _ (by positivity)

include F in
theorem shift_identity : 1 - 2 * ((q : ℝ) + 1) * c N q + c N q ^ 2 * N = 0 := by
  have hn : 0 < N := by have := F.order; omega
  have hq : (8 : ℝ) ≤ q := by exact_mod_cast F.hq
  apply mul_right_cancel₀ (show (N : ℝ) ≠ 0 by positivity)
  have t := Real.sq_sqrt (show (0 : ℝ) ≤ q - 4 by linarith)
  calc
    _ = (N : ℝ) - 2 * (q + 1) * (c N q * N) + (c N q * N)^2 := by ring
    _ = _ := by rw [F.cN, F.order_real]; unfold shift; linarith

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
    -4 ≤ (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ∧
      (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ≤ 4 := by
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
    filter_mem_eq_inter, inter_eq_right.mpr sub, F.missing, squareB] at hk
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    E, entry, Matrix.of_apply, if_neg dn, sub_zero, abs_le] at hk
  push_cast at hk
  constructor <;> linarith

theorem traceA : (A F).trace = 0 := by
  simp [Matrix.trace, A, entry, F.loopless]

theorem traceAE : (A F * E F).trace = (N : ℝ) + 2 * F.core.card := by
  have h (x) : (A F * E F) x x = ((F.M x).card : ℝ) := by
    exact entry_mul _ _ F.symD _ _
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, h, ← Nat.cast_sum]
  simp only [F.m_eq, sum_add_distrib, sum_const, ← sum_filter, filter_mem_eq_inter,
    univ_inter, smul_eq_mul, card_univ, Fintype.card_fin]
  push_cast
  ring

theorem traceAEE :
    0 ≤ (A F * E F * E F).trace ∧ (A F * E F * E F).trace ≤ 6 * N := by
  have val (i) : (E F * (A F * E F)) i i =
      ((∑ y ∈ F.D i, (F.red y ∩ F.D i).card : ℕ) : ℝ) := by
    unfold E A
    rw [row_mul, Nat.cast_sum]
    exact sum_congr rfl fun y _ => entry_mul _ _ F.symD y i
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply, val]
  constructor
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := sum_le_sum (s := (univ : Finset V)) (fun i _ => F.defect_edges i)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h
  rw [← Nat.cast_sum, mul_comm 6]
  exact_mod_cast h

theorem moment_eq (a u t : ℝ) :
    moment a u t F.B F.E =
      u * ((N : ℝ) + 2 * F.core.card) + t * (F.A * F.E * F.E).trace -
        (a + 4*u + 16*t) * shift q := by
  unfold moment B
  rw [sub_mul, sub_mul, Matrix.smul_mul, JE, Matrix.smul_mul, Matrix.smul_mul, JE]
  simp only [Matrix.trace_sub, Matrix.trace_smul, traceJ, traceA, traceAE, smul_eq_mul]
  rw [← F.cN]
  ring

theorem sum_poly (a u t : ℝ) :
    moment a u t (B F) (E F) = ∑ i, poly q a u t ((hermitian F).eigenvalues i) := by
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

/-- For odd order the signed sum lies within N times e of an odd multiple of R. -/
theorem odd_sign_count (m : ℕ) (R e : ℝ) (he : 0 ≤ e) (hr : e < R) (f : V → ℝ)
    (bounds : ∀ i, (R-e)^2 ≤ f i ^ 2 ∧ f i ^ 2 ≤ (R+e)^2)
    (lo : (2 * (m : ℝ) - 1) * R + N * e < -(∑ i, f i))
    (hi : -(∑ i, f i) < (2 * (m : ℝ) + 1) * R - N * e)
    (odd : Odd N) : False := by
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
  have h₁ : 2 * (S.card : ℝ) + 2 * m < N + 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold S
    linarith
  have h₂ : (N : ℝ) < 2 * S.card + 2 * m + 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold S
    linarith
  have : 2 * S.card + 2 * m < N + 1 := by exact_mod_cast h₁
  have : N < 2 * S.card + 2 * m + 1 := by exact_mod_cast h₂
  obtain ⟨k,hk⟩ := odd
  omega

theorem exclude (m : ℕ) (a u t R e : ℝ) (he : 0 ≤ e) (hr : e < R)
    (bounds : ∀ v : ℝ, -4 ≤ v → v ≤ 4 →
      (R-e)^2 ≤ (q-v)*(a+u*v+t*v^2)^2 ∧ (q-v)*(a+u*v+t*v^2)^2 ≤ (R+e)^2)
    (lo : (2 * (m : ℝ) - 1) * R + N * e < -moment a u t F.B F.E)
    (hi : -moment a u t F.B F.E < (2 * (m : ℝ) + 1) * R - N * e) : False := by
  rw [F.sum_poly] at lo hi
  refine odd_sign_count m R e he hr _ (fun i => ?_) lo hi ?_
  · rw [poly_sq]
    exact bounds _ (F.support i).1 (F.support i).2
  rw [F.order]
  simp [← Nat.not_even_iff_odd, Nat.even_add, Nat.even_pow, F.even, show ¬Even 5 by decide]

/-- The scaled degree-five polynomial on the defect interval [-4,4]. -/
theorem four_error (Q r : ℝ) (hq : 118 ≤ Q) (hr : r^2 = Q)
    (d : ℝ) (hd : -4 ≤ d) (hu : d ≤ 4) :
    (8*Q^3 - 163)^2 ≤ (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ∧
    (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ≤ (8*Q^3 + 163)^2 := by
  have pos : 0 ≤ Q := by linarith
  have e : (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 =
      64*Q^6 - 40*Q^3*d^3 - 15*Q^2*d^4 - 9*Q*d^5 := by
    rw [show r*(8*Q^2)+r*(4*Q)*d+r*3*d^2 = r*(8*Q^2+4*Q*d+3*d^2) by ring,
      mul_pow, hr]
    ring
  have power (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
      -(c * 4^n) ≤ c*d^n ∧ c*d^n ≤ c * 4^n := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hc, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hd,hu⟩) _) hc
  have a := power 3 (40*Q^3) (by positivity)
  have b := power 4 (15*Q^2) (by positivity)
  have c := power 5 (9*Q) (by positivity)
  have p : 0 ≤ Q - 118 := by linarith
  have margin : 0 ≤ 48*(Q-118)^3 + 13152*(Q-118)^2 + 1089600*(Q-118) + 24283319 := by
    positivity
  rw [e]
  constructor <;> linarith only [a,b,c,margin]

theorem core_envelope (r C : ℝ) (hr : 0 ≤ r)
    (cs : C^2 - (4*r^2 + 1)*C ≤ (r^4 + r^2 + 5)*r^2) :
    C ≤ r^3 + 2*r^2 + 3*r + 1 := by
  by_contra! h
  have pos : 0 < C + (r^3 + 2*r^2 + 3*r + 1) - (4*r^2 + 1) := by
    linarith [show 0 ≤ r^3 by positivity]
  have gap : 0 ≤ r^4 + r^3 + 2*r^2 + 3*r := by positivity
  linarith only [cs, gap, mul_pos (sub_pos.mpr h) pos]

private theorem product_lower {r y a b : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y)
    (h : r^2 + a ≤ y^2) (margin : 2*b*r^2 + b^2 ≤ a*r^2) :
    r^2 + b ≤ r*y := by
  by_contra! bad
  have := mul_pos (sub_pos.mpr bad) (show 0 < r^2 + b + r*y by
    linarith [mul_nonneg hr hy])
  linarith only [this, margin, mul_le_mul_of_nonneg_left h (sq_nonneg r)]

set_option maxHeartbeats 800000 in
/-- For z = 4m − 2 the negative moment lies strictly between the odd multiples
2m − 3 and 2m − 1 of the scale, even after allowing for all sign errors. -/
theorem margins (z r s C L : ℝ) (hr : 10 ≤ r) (hz : 10 ≤ z)
    (hlo : z^2 + 18 ≤ r^2) (hhi : r^2 + 22 ≤ (z+2)^2) (hs : 0 ≤ s)
    (hsq : s^2 = r^2 - 4) (hc : 0 ≤ C) (hC : C ≤ r^3 + 2*r^2 + 3*r + 1)
    (hl : 0 ≤ L) (hL : L ≤ 6*(r^4 + r^2 + 5)) :
    let T := (r*(8*(r^2)^2) + 4*(r*(4*r^2)) + 16*(r*3))*(r^2 + 1 - s)
      - (r*(4*r^2))*(r^4 + r^2 + 5 + 2*C) - r*3*L
    (z/2-2)*(8*(r^2)^3) + (r^4 + r^2 + 5)*163 < T ∧
      T < (z/2)*(8*(r^2)^3) - (r^4 + r^2 + 5)*163 := by
  dsimp only
  have p : 0 ≤ r-10 := by linarith
  have rp : 0 ≤ r := by linarith
  have sp : 0 ≤ 8*r^4 + 16*r^2 + 48 := by positivity
  have zp : 0 ≤ 4*r^5 := by positivity
  constructor
  · have u := mul_le_mul_of_nonneg_left
      (show r*s ≤ r^2-2 by linarith only [hsq, sq_nonneg (r-s)]) sp
    have v := mul_le_mul_of_nonneg_left hC (show 0 ≤ 8*r^3 by positivity)
    have w := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3*r by positivity)
    have t := mul_le_mul_of_nonneg_right
      (show r*z ≤ r^2-9 by linarith only [hlo, sq_nonneg (r-z)]) zp
    have gap : 0 < 22*(r-10)^5 + 913*(r-10)^4 + 14538*(r-10)^3 +
        108161*(r-10)^2 + 353778*(r-10) + 328961 := by positivity
    linarith only [u,v,w,t,gap]
  have rz := product_lower (b := 10) rp (by linarith) hhi (by nlinarith)
  have rs := product_lower (a := -4) (b := -3) rp hs (by linarith) (by nlinarith)
  have gap : 0 < 20*(r-10)^5 + 829*(r-10)^4 + 13116*(r-10)^3 +
      95917*(r-10)^2 + 299492*(r-10) + 228261 := by positivity
  linarith only [gap, mul_le_mul_of_nonneg_right rz zp, mul_le_mul_of_nonneg_left rs sp,
    show 0 ≤ 8*r^3*C by positivity, show 0 ≤ 3*r*L by positivity]

set_option maxHeartbeats 600000 in
include F in
theorem band (m : ℕ) (hm : 3 ≤ m)
    (hlo : 4*(2*m-1)^2 + 18 ≤ q) (hhi : q ≤ 4*(2*m)^2 - 22) : False := by
  let r := Real.sqrt q
  let s := Real.sqrt (q - 4 : ℝ)
  let z : ℝ := 4*m-2
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : 10 ≤ z := by unfold z; linarith
  have rr : r^2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have low : z^2 + 18 ≤ r^2 := by
    have e := (Nat.cast_le (α := ℝ)).mpr hlo
    push_cast [Nat.cast_sub (show 1 ≤ 2*m by omega)] at e
    unfold z
    linarith only [e,rr]
  have high : r^2 + 22 ≤ (z+2)^2 := by
    have e : (q : ℝ) + 22 ≤ 4*(2*(m : ℝ))^2 := by
      exact_mod_cast (show q + 22 ≤ 4*(2*m)^2 by omega)
    unfold z
    linarith only [e,rr]
  have hr : 10 ≤ r := by nlinarith
  have hq : (118 : ℝ) ≤ q := by nlinarith
  have ss : s^2 = r^2 - 4 := by rw [rr]; exact Real.sq_sqrt (by linarith)
  have order : (N : ℝ) = r^4 + r^2 + 5 := by
    rw [show r^4 = (r^2)^2 by ring, rr]
    exact F.order_real
  have cs := F.core_cs
  rw [order, ← rr] at cs
  have cap := core_envelope r _ rp cs
  obtain ⟨hl,hu⟩ := F.traceAEE
  rw [order] at hu
  have bounds := margins z r s F.core.card _ hr hz low high
    (Real.sqrt_nonneg _) ss (Nat.cast_nonneg _) cap hl hu
  have large : 163 < 8*(q : ℝ)^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 118) hq 3]
  apply F.exclude (m-1) (r*(8*q^2)) (r*(4*q)) (r*3) (8*q^3) 163
    (by norm_num) large (four_error q r hq rr)
  all_goals
    rw [F.moment_eq, order, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    unfold shift
    dsimp only [z, s] at bounds
    rw [← rr] at bounds ⊢
    linarith only [bounds]

end
end Graph
end EvenT3

/-- The first band runs from 118 through 122. -/
theorem r_c4_book_even_t3_band_le (m q : ℕ) (hm : 3 ≤ m) (heven : Even q)
    (hlo : 4*(2*m-1)^2 + 18 ≤ q) (hhi : q ≤ 4*(2*m)^2 - 22) :
    C4BookGraph (q^2 + q + 5) (q^2 - q + 3) → False :=
  fun G => (EvenT3.ofBook (by omega) heven G).band m hm hlo hhi

theorem r_c4_b13809_le_14047 : C4BookGraph 14047 13809 → False :=
  r_c4_book_even_t3_band_le 3 118 (by decide) (by decide) (by decide) (by decide)

theorem r_c4_b261635_le_262661 : C4BookGraph 262661 261635 → False :=
  r_c4_book_even_t3_band_le 6 512 (by decide) (by decide) (by decide) (by decide)

theorem r_c4_b67100675_le_67117061 : C4BookGraph 67117061 67100675 → False :=
  r_c4_book_even_t3_band_le 23 8192 (by decide) (by decide) (by decide) (by decide)

open Filter Topology

namespace EvenT3

open scoped Classical in
/-- The selected indices k below n, with even parameter q = 2k. -/
noncomputable def indices (n : ℕ) : Finset ℕ :=
  (range n).filter fun k => ∃ j : ℕ, 2 ≤ j ∧
    8*j^2 + 8*j + 11 ≤ k ∧ k + 11 ≤ 8*(j+1)^2

private theorem mem_block {k n : ℕ} : k ∈ indices n ↔ k < n ∧
    ∃ j : ℕ, 2 ≤ j ∧ 8*j^2 + 8*j + 11 ≤ k ∧ k + 11 ≤ 8*(j+1)^2 := by
  simp [indices]

theorem mem_indices {k n : ℕ} : k ∈ indices n ↔ k < n ∧
    ∃ m : ℕ, 3 ≤ m ∧ 4*(2*m-1)^2 + 18 ≤ 2*k ∧ 2*k ≤ 4*(2*m)^2 - 22 := by
  rw [mem_block]
  refine and_congr_right fun _ => ?_
  have step (j : ℕ) (hj : 2 ≤ j) :
      8*j^2 + 8*j + 11 ≤ k ∧ k + 11 ≤ 8*(j+1)^2 ↔
      4*(2*(j+1)-1)^2 + 18 ≤ 2*k ∧ 2*k ≤ 4*(2*(j+1))^2 - 22 := by
    rw [show 2*(j+1)-1 = 2*j+1 by omega,
      Nat.le_sub_iff_add_le (by nlinarith : 22 ≤ 4*(2*(j+1))^2)]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> nlinarith
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j+1, by omega, (step j hj).mp h⟩
  rintro ⟨_ | j,hj,h⟩
  · omega
  exact ⟨j, by omega, (step j (by omega)).mpr h⟩

theorem bound_of_mem_indices {k n : ℕ} (h : k ∈ indices n) :
    C4BookGraph ((2*k)^2 + 2*k + 5) ((2*k)^2 - 2*k + 3) → False := by
  obtain ⟨_,m,hm,lo,hi⟩ := mem_indices.mp h
  exact r_c4_book_even_t3_band_le m _ hm (even_two_mul k) lo hi

open scoped Classical in
private theorem mono_indices : Monotone indices :=
  fun _ _ h => filter_subset_filter _ (range_mono h)

private theorem block (m : ℕ) (hm : 2 ≤ m) :
    indices (8*(m+1)^2) \ indices (8*m^2) = Ico (8*m^2 + 8*m + 11) (8*(m+1)^2 - 10) := by
  ext k
  rw [Finset.mem_sdiff, mem_block, mem_block, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hk,j,hj,l,u⟩,hn⟩
    have low : 8*m^2 ≤ k := le_of_not_gt fun h => hn ⟨h,j,hj,l,u⟩
    have eq : j = m := by
      rcases lt_trichotomy j m with h | h | h
      · have : (j+1)^2 ≤ m^2 := Nat.pow_le_pow_left h 2
        omega
      · exact h
      · have : (m+1)^2 ≤ j^2 := Nat.pow_le_pow_left h 2
        omega
    subst j
    omega
  rintro ⟨l,u⟩
  exact ⟨⟨by omega,m,hm,l,by omega⟩, fun h => by omega⟩

/-- Each new block adds 8m − 13 indices at the step from m to m+1. -/
theorem count_square (m : ℕ) (hm : 2 ≤ m) :
    (indices (8*m^2)).card + 17*m = 4*m^2 + 18 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e : indices (8*2^2) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨lt,j,hj,l,_⟩ := mem_block.mp hk
      nlinarith
    rw [e, card_empty]
    decide
  | succ m hm ih =>
    have sub := mono_indices (show 8*m^2 ≤ 8*(m+1)^2 by gcongr; omega)
    have h := congrArg Finset.card (block m hm)
    rw [card_sdiff_of_subset sub, Nat.card_Ico] at h
    have := card_le_card sub
    rw [show (m+1)^2 = m^2 + 2*m + 1 by ring] at this h ⊢
    omega

end EvenT3

open EvenT3 in
/-- Density of the spectral bands among even parameters. -/
theorem r_c4_book_even_t3_density :
    Tendsto (fun n : ℕ => ((EvenT3.indices n).card : ℝ) / n) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨u,hu⟩ := exists_nat_gt (4 / ε)
  refine ⟨8*(u+2)^2, fun n hn => ?_⟩
  let m := (n/8).sqrt
  have mu : u+2 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have hm : 2 ≤ m := by omega
  have low : 8*m^2 ≤ n := by have : m^2 ≤ n/8 := Nat.sqrt_le' _; omega
  have high : n < 8*(m+1)^2 := by have : n/8 < (m+1)^2 := Nat.lt_succ_sqrt' _; omega
  have l := card_le_card (mono_indices low)
  have h := card_le_card (mono_indices high.le)
  have a := count_square m hm
  have b := count_square (m+1) (by omega)
  rw [show (m+1)^2 = m^2 + 2*m + 1 by ring] at high h b
  have lb : (n : ℝ) ≤ 2*(indices n).card + 50*(m : ℝ) := by
    exact_mod_cast (show n ≤ 2*(indices n).card + 50*m by omega)
  have ub : 2*((indices n).card : ℝ) ≤ n := by
    exact_mod_cast (show 2*(indices n).card ≤ n by omega)
  have g : 8*(m : ℝ)^2 ≤ n := by exact_mod_cast low
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) g
  have ue : 4 < m*ε := (div_lt_iff₀ he).mp
    (hu.trans_le (by exact_mod_cast (show u ≤ m by omega)))
  have err : 50*(m : ℝ) < 2*n*ε := by
    linarith only [mp, mul_lt_mul_of_pos_right ue mp, mul_le_mul_of_nonneg_right g he.le]
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ np]
    linarith only [lb,err]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ np]
  linarith only [ub,mul_pos np he]

namespace AllT3

/-- All selected even parameters below n, including n − 1 when n is odd
and the last even parameter belongs to a band. -/
noncomputable def indices (n : ℕ) : Finset ℕ :=
  (EvenT3.indices ⌈(1/2 : ℝ) * n⌉₊).image fun k => 2*k

theorem mem_indices {q n : ℕ} : q ∈ indices n ↔ q < n ∧ Even q ∧
    ∃ m : ℕ, 3 ≤ m ∧ 4*(2*m-1)^2 + 18 ≤ q ∧ q ≤ 4*(2*m)^2 - 22 := by
  rw [indices, mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨lt,h⟩ := EvenT3.mem_indices.mp hk
    have := Nat.lt_ceil.mp lt
    exact ⟨by exact_mod_cast (show 2*(k : ℝ) < n by linarith), even_two_mul k, h⟩
  rintro ⟨lt,⟨k,hk⟩,h⟩
  rw [← two_mul] at hk
  subst q
  refine ⟨k, EvenT3.mem_indices.mpr ⟨Nat.lt_ceil.mpr ?_, h⟩, rfl⟩
  have : 2*(k : ℝ) < n := by exact_mod_cast lt
  linarith

theorem bound_of_mem_indices {q n : ℕ} (h : q ∈ indices n) :
    q < n ∧ Even q ∧ (C4BookGraph (q^2 + q + 5) (q^2 - q + 3) → False) := by
  obtain ⟨lt,he,m,hm,lo,hi⟩ := mem_indices.mp h
  exact ⟨lt,he,r_c4_book_even_t3_band_le m _ hm he lo hi⟩

theorem card_indices (n : ℕ) : (indices n).card = (EvenT3.indices ⌈(1/2 : ℝ) * n⌉₊).card :=
  card_image_of_injective _ (by intro i j h; dsimp at h; omega)

end AllT3

/-- Density of the same selected even parameters among all natural numbers. -/
theorem r_c4_book_all_t3_density :
    Tendsto (fun n : ℕ => ((AllT3.indices n).card : ℝ) / n) atTop (𝓝 (1/4)) := by
  let k := fun n : ℕ => ⌈(1/2 : ℝ) * n⌉₊
  have top : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun b => eventually_atTop.2 ⟨2*b+1, fun n hn => ?_⟩
    have lt : 2*(b : ℝ) < n := by exact_mod_cast (show 2*b < n by omega)
    exact (Nat.lt_ceil.mpr (show (b : ℝ) < (1/2 : ℝ) * n by linarith)).le
  have half : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 (1/2)) :=
    (tendsto_nat_ceil_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1/2)).comp
      tendsto_natCast_atTop_atTop
  rw [show (1 : ℝ)/4 = (1/2)*(1/2) by norm_num]
  apply ((r_c4_book_even_t3_density.comp top).mul half).congr'
  filter_upwards [top.eventually (eventually_ge_atTop 1)] with n hn
  have pos : (k n : ℝ) ≠ 0 := by exact_mod_cast (show k n ≠ 0 by omega)
  rw [AllT3.card_indices]
  change ((EvenT3.indices (k n)).card : ℝ) / k n * (k n / (n : ℝ)) =
    ((EvenT3.indices (k n)).card : ℝ) / n
  rw [← mul_div_assoc, div_mul_cancel₀ _ pos]

private theorem dyadic_scale {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    ∃ i : ℕ, 1/2 < (2 : ℝ)^i*d ∧ (2 : ℝ)^i*d ≤ 1 := by
  obtain ⟨i,l,u⟩ := exists_nat_pow_near ((one_le_div hd).mpr hu) (by norm_num : (1 : ℝ) < 2)
  rw [pow_succ, div_lt_iff₀ hd] at u
  exact ⟨i, by linarith, (le_div_iff₀ hd).mp l⟩

/-- Doubling first brings the fractional part above one half. Doubling
the remaining distance to the next integer then places it in [1/4,1/2]. -/
private theorem dyadic_window {x : ℝ} (hx : 0 ≤ x) (hi : Irrational x) :
    ∃ i m : ℕ, (m : ℝ)-1/2 ≤ (2 : ℝ)^i*x ∧ (2 : ℝ)^i*x ≤ m-1/4 := by
  let k := ⌊x⌋₊
  have pos : (k : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx) (hi.ne_nat k).symm
  obtain ⟨i,l,u⟩ := dyadic_scale (sub_pos.mpr pos)
    (by unfold k; linarith [Nat.lt_floor_add_one x])
  let n := 2^i*k+1
  have hn : (n : ℝ) = 2^i*(k : ℝ)+1 := by simp [n]
  have ne : (2 : ℝ)^i*x ≠ n := by
    exact_mod_cast (hi.natCast_mul (Nat.two_pow_pos i).ne').ne_nat n
  have lt : (2 : ℝ)^i*x < n := lt_of_le_of_ne (by linarith only [hn,u]) ne
  obtain ⟨j,l',u'⟩ := dyadic_scale (d := 2*((n : ℝ)-2^i*x))
    (by linarith only [lt]) (by linarith only [hn,l])
  refine ⟨j+i,2^j*n,?_⟩
  rw [pow_add]
  push_cast
  constructor <;> linarith only [l',u']

/-- The selected spectral bands contain arbitrarily large powers of two. -/
theorem r_c4_book_pow2_t3_bands :
    Set.Infinite {q : ℕ | (∃ a : ℕ, q = 2^a) ∧ q ∈ AllT3.indices (q+1)} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let x := (2 : ℝ)^(b+1) * Real.sqrt 2
  have hi : Irrational x := by
    simpa [x] using irrational_sqrt_two.natCast_mul (Nat.two_pow_pos (b+1)).ne'
  obtain ⟨i,m,l,u⟩ := dyadic_window (by unfold x; positivity) hi
  let a := (i+(b+1))*2+5
  let y := (2 : ℝ)^i*x
  have eq : (2 : ℝ)^a = 16*y^2 := by
    unfold a y x
    rw [pow_add, pow_mul, pow_add, ← mul_assoc, mul_pow _ (Real.sqrt 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have big : (128 : ℝ) ≤ 2^a := by
    exact_mod_cast (show 128 ≤ 2^a from Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold a; omega : 7 ≤ a))
  have yp : 0 ≤ y := by unfold y x; positivity
  have ym : 2 ≤ y := by nlinarith only [big,eq,yp]
  have hm : 3 ≤ m := by exact_mod_cast (show (2 : ℝ) < m by linarith only [ym,u])
  have mp : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have lower : 4*(2*m-1)^2 ≤ 2^a := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(m : ℝ)-1)
      (show 2*(m : ℝ)-1 ≤ 2*y by linarith only [l]) 2
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub (show 1 ≤ 2*m by omega)]
    linarith only [h,eq]
  have upper : 2^a + 22 ≤ 4*(2*m)^2 := by
    have h := pow_le_pow_left₀ yp u 2
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [h,eq,mp]
  refine ⟨2^a, ⟨⟨a,rfl⟩, AllT3.mem_indices.mpr ⟨by omega,
    even_two.pow_of_ne_zero (by unfold a; omega), m, hm, ?_, Nat.le_sub_of_add_le upper⟩⟩,
    lt_trans (by unfold a; omega : b < a) Nat.lt_two_pow_self⟩
  -- Four times an odd square is 4 modulo 32, so the lower gap is at least 28.
  obtain ⟨t,ht⟩ := Nat.pow_dvd_pow 2 (show 5 ≤ a by unfold a; omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨k,hk⟩ := Nat.even_mul_succ_self j
  have e : 4*(2*j.succ-1)^2 = 32*k+4 := by
    rw [show 2*j.succ-1 = 2*j+1 by omega]
    linarith only [hk]
  omega
