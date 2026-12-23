import InfiniteC4Books
import C4OddBooks
import C4RegularParity
import C4EvenT2DensityOne
import Mathlib.Algebra.Order.Chebyshev

/-!
# Quadrilaterals versus books at offsets two and four

The parameter b is 0 for odd q and 1 for even q. The missed pairs have
degree 3 + 2b. Their red part has degrees b and b + 2. Transport isolates
the vertices of higher degree, giving a second moment bound on their number.
This controls the first mixed trace in a degree-five sign approximation.
-/

open Finset

namespace BookOffsets

structure Graph (N q b : ℕ) extends C4BookGraph N (q^2 - q + (2 + 2*b)) where
  order : N = q^2 + q + (3 + 2*b) + 1
  hq : 7 ≤ q
  config : (b = 0 ∧ Odd q) ∨ (b = 1 ∧ Even q)
  degree : ∀ x, (red x).card = q + 1

variable {N q b : ℕ}

def ofBook (order : N = q^2 + q + (3 + 2*b) + 1) (hq : 7 ≤ q)
    (config : (b = 0 ∧ Odd q) ∨ (b = 1 ∧ Even q))
    (G : C4BookGraph N (q^2 - q + (2 + 2*b))) : Graph N q b where
  toC4BookGraph := G
  order := order
  hq := hq
  config := config
  degree := by
    have : q ≤ q^2 := by nlinarith
    exact G.degree_at_gap_two (by omega) (by omega) (by omega)

namespace Graph

variable (G : Graph N q b)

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

theorem missing (x) : (G.D x).card = 3 + 2*b := by
  have h := G.missing_count x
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

theorem m_ge (x) : b ≤ (G.M x).card := by
  obtain ⟨k,hk⟩ := G.m_parity x
  rw [G.degree] at hk
  rcases G.config with ⟨hb,_⟩ | ⟨hb,u,hu⟩ <;> omega

def core := univ.filter fun x => (G.M x).card = b + 2
def hitsCore (x) := (G.red x ∩ G.core).card

theorem core_iff {x} : x ∈ G.core ↔ (G.M x).card = b + 2 := by simp [core]

theorem m_eq (x) : (G.M x).card = b + if x ∈ G.core then 2 else 0 := by
  have split := G.splitD x
  rw [G.missing] at split
  have small : (G.M x).card < (G.red x).card := by
    rw [G.degree]
    have := G.hq
    have := G.config
    omega
  obtain ⟨y,hy,ht⟩ := exists_mem_notMem_of_card_lt_card small
  have := (G.m_ge y).trans (G.transport_bound hy ht)
  obtain ⟨k,hk⟩ := G.m_parity x
  rw [G.degree] at hk
  simp only [G.core_iff]
  split
  · assumption
  rcases G.config with ⟨hb,u,hu⟩ | ⟨hb,u,hu⟩ <;> omega

theorem core_isolation {x} (hx : x ∈ G.core) : G.red x ∩ G.core ⊆ G.M x := by
  intro y hy
  obtain ⟨a,c⟩ := mem_inter.mp hy
  by_contra ht
  have h := G.transport_bound a ht
  have e := G.splitD x
  rw [G.missing, G.core_iff.mp hx] at e
  rw [G.core_iff.mp c] at h
  omega

theorem odd_isolation (F : Graph N q 0) {x} (hx : x ∈ F.core) :
    F.red x ∩ F.core = F.M x := by
  refine Subset.antisymm (F.core_isolation hx) fun y hy => mem_inter.mpr ⟨(mem_inter.mp hy).1, ?_⟩
  have h := card_pos.mpr (show (F.M y).Nonempty from ⟨x, F.symM.mp hy⟩)
  rw [F.m_eq] at h
  split at h <;> first | assumption | omega

/-- Subtract the contributions from the core before applying Cauchy–Schwarz.
The loss t counts missed core vertices and squared internal degrees together. -/
theorem core_cs (a t : ℕ) (ha : a ≤ q + 1) (ht : t ≤ q)
    (cap : ∀ x ∈ G.core, G.hitsCore x ≤ a)
    (loss : ∀ x ∈ G.core, t ≤ (G.D x ∩ G.core).card + G.hitsCore x ^ 2) :
    (G.core.card : ℝ)^2 - ((N : ℝ) - ((q : ℝ)+1-a)^2 - (q-t)) * G.core.card ≤
      (N : ℝ) * (q-t) := by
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
  have l : G.core.card * (q + 1 - a) ≤ ∑ x ∈ G.coreᶜ, G.hitsCore x := by
    have u := sum_le_sum (s := G.core) (g := fun _ => a) cap
    rw [sum_const, smul_eq_mul] at u
    rw [← sum_add_sum_compl G.core] at first
    rw [Nat.mul_sub]
    omega
  have u : (∑ x ∈ G.coreᶜ, G.hitsCore x ^ 2) ≤ G.core.card * (G.core.card + (q-t)) := by
    have h := sum_le_sum (s := G.core)
      (f := fun y => ∑ x ∈ G.red y, G.hitsCore x)
      (g := fun y => G.hitsCore y ^ 2 + (G.core.card + (q-t))) fun y hy => by
        have v := G.second y G.core
        rw [if_pos hy, if_pos hy, G.degree] at v
        have w := loss y hy
        unfold hitsCore at *
        omega
    rw [← second, sum_add_distrib, sum_const, smul_eq_mul, ← sum_add_sum_compl G.core] at h
    omega
  have cs := sq_sum_le_card_mul_sum_sq (s := G.coreᶜ) (f := G.hitsCore)
  rw [Nat.cast_id, card_compl, Fintype.card_fin] at cs
  have bound := (Nat.pow_le_pow_left l 2).trans (cs.trans (Nat.mul_le_mul_left _ u))
  have sub : G.core.card ≤ N := by simpa using card_le_univ G.core
  have hc := (Nat.cast_le (α := ℝ)).mpr bound
  push_cast [Nat.cast_sub sub, Nat.cast_sub ha, Nat.cast_sub ht] at hc
  rcases Nat.eq_zero_or_pos G.core.card with hz | hp
  · rw [hz, Nat.cast_zero, mul_zero, zero_pow (by decide), sub_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ht))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < G.core.card by exact_mod_cast hp)
  linarith only [hc]

theorem odd_cs (F : Graph N q 0) :
    (F.core.card : ℝ)^2 - (2*q + 9) * F.core.card ≤ (N : ℝ) * (q-6) := by
  have cap (x) (hx : x ∈ F.core) : F.hitsCore x = 2 := by
    unfold hitsCore
    rw [F.odd_isolation hx, F.core_iff.mp hx]
  have h := F.hq
  have cs := F.core_cs 2 6 (by omega) (by omega) (fun x hx => (cap x hx).le) fun x hx => by
    have sub : F.M x ⊆ F.D x ∩ F.core := fun y hy =>
      mem_inter.mpr ⟨(mem_inter.mp hy).2, (mem_inter.mp ((F.odd_isolation hx).symm ▸ hy :
        y ∈ F.red x ∩ F.core)).2⟩
    have := card_le_card sub
    rw [F.core_iff.mp hx] at this
    rw [cap x hx]
    omega
  have e : (N : ℝ) = (q : ℝ)^2 + q + 4 := by
    exact_mod_cast (show N = q^2 + q + 4 by have := F.order; omega)
  rw [e] at cs ⊢
  norm_num at cs
  linarith only [cs]

theorem even_cs (F : Graph N q 1) :
    (F.core.card : ℝ)^2 - (4*q + 2) * F.core.card ≤ (N : ℝ) * q := by
  have h := F.hq
  have cs := F.core_cs 3 0 (by omega) (by omega) (fun x hx => by
    have := card_le_card (F.core_isolation hx)
    rw [F.core_iff.mp hx] at this
    exact this) (fun _ _ => Nat.zero_le _)
  have e : (N : ℝ) = (q : ℝ)^2 + q + 6 := by
    exact_mod_cast (show N = q^2 + q + 6 by have := F.order; omega)
  rw [e] at cs ⊢
  norm_num at cs
  linarith only [cs]

variable (F : Graph N q b)

/-- Both ends of any red edge inside D lie in Q. -/
theorem defect_edges (i) :
    (∑ y ∈ F.D i, (F.red y ∩ F.D i).card) + (if i ∈ F.core then 6 else 0) ≤ 6 + 6*b := by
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
  have c := F.config
  have cases : (F.Q i).card = 1 ∨ (F.Q i).card = 2 ∨ (F.Q i).card = 3 ∨ (F.Q i).card = 4 := by
    split at split <;> omega
  split_ifs at split ⊢ <;> rcases cases with hq | hq | hq | hq <;> rw [hq] at h <;> omega

open EvenT2.Graph (entry J entry_mul row_mul entry_J J_square traceJ
  moment poly poly_sq sign_count)
open Matrix Unitary

noncomputable section

local notation "V" => Fin N
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

def d (b : ℕ) : ℝ := 3 + 2*(b : ℝ)
def shift (q b : ℕ) : ℝ := q + 1 - Real.sqrt (q - d b)
def c (N q b : ℕ) : ℝ := shift q b / N

def A := entry F.red
def E := entry F.D
def B := A F - c N q b • J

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

theorem JE : J * E F = d b • J :=
  (entry_J _ F.symD _ (fun i => by simp [F.missing, d])).2

include F in
theorem order_real : (N : ℝ) = (q : ℝ)^2 + q + d b + 1 := by
  unfold d
  exact_mod_cast F.order

include F in
theorem cN : c N q b * N = shift q b := by
  have hn : 0 < N := by have := F.order; omega
  exact div_mul_cancel₀ _ (by positivity)

include F in
theorem shift_identity : 1 - 2 * ((q : ℝ) + 1) * c N q b + c N q b ^ 2 * N = 0 := by
  have hn : 0 < N := by have := F.order; omega
  have hq : d b ≤ q := by
    unfold d
    exact_mod_cast (show 3 + 2*b ≤ q by have := F.config; have := F.hq; omega)
  apply mul_right_cancel₀ (show (N : ℝ) ≠ 0 by positivity)
  have t := Real.sq_sqrt (show (0 : ℝ) ≤ q - d b by linarith)
  calc
    _ = (N : ℝ) - 2 * (q + 1) * (c N q b * N) + (c N q b * N)^2 := by ring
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
    -d b ≤ (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ∧
      (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ≤ d b := by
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
  unfold d
  constructor <;> linarith

theorem traceA : (A F).trace = 0 := by
  simp [Matrix.trace, A, entry, F.loopless]

theorem traceAE : (A F * E F).trace = b * (N : ℝ) + 2 * F.core.card := by
  have h (x) : (A F * E F) x x = ((F.M x).card : ℝ) := by
    exact entry_mul _ _ F.symD _ _
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, h, ← Nat.cast_sum]
  simp only [F.m_eq, sum_add_distrib, sum_const, ← sum_filter, filter_mem_eq_inter,
    univ_inter, smul_eq_mul, card_univ, Fintype.card_fin]
  push_cast
  ring

theorem traceAEE :
    0 ≤ (A F * E F * E F).trace ∧
    (A F * E F * E F).trace + 6 * F.core.card ≤ (6 + 6*(b : ℝ)) * N := by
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
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    sum_const, smul_eq_mul, smul_eq_mul, card_univ, Fintype.card_fin] at h
  rw [← Nat.cast_sum, mul_comm 6, mul_comm _ (N : ℝ)]
  exact_mod_cast h

theorem moment_eq (a u t : ℝ) :
    moment a u t F.B F.E =
      u * (b * (N : ℝ) + 2 * F.core.card) + t * (F.A * F.E * F.E).trace -
        (a + d b*u + (d b)^2*t) * shift q b := by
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


theorem exclude (m : ℕ) (a u t R e : ℝ) (he : 0 ≤ e) (hr : e < R)
    (bounds : ∀ v : ℝ, -d b ≤ v → v ≤ d b →
      (R-e)^2 ≤ (q-v)*(a+u*v+t*v^2)^2 ∧ (q-v)*(a+u*v+t*v^2)^2 ≤ (R+e)^2)
    (lo : (2 * (m : ℝ) - 2) * R + N * e < -moment a u t F.B F.E)
    (hi : -moment a u t F.B F.E < (2 * (m : ℝ)) * R - N * e) : False := by
  rw [F.sum_poly] at lo hi
  refine sign_count m R e he hr _ (fun i => ?_) lo hi ?_
  · rw [poly_sq]
    exact bounds _ (F.support i).1 (F.support i).2
  rw [F.order, show q^2 + q + (3 + 2*b) + 1 = q*(q+1) + 2*(2+b) by ring]
  exact (Nat.even_mul_succ_self q).add (even_two_mul _)

/-- Uniform error on the larger defect interval after scaling by 8√q. -/
theorem five_error (Q r : ℝ) (hq : 292 ≤ Q) (hr : r^2 = Q)
    (d : ℝ) (hd : -5 ≤ d) (hu : d ≤ 5) :
    (8*Q^3 - 316)^2 ≤ (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ∧
    (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ≤ (8*Q^3 + 316)^2 := by
  have pos : 0 ≤ Q := by linarith
  have e : (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 =
      64*Q^6 - 40*Q^3*d^3 - 15*Q^2*d^4 - 9*Q*d^5 := by
    rw [show r*(8*Q^2)+r*(4*Q)*d+r*3*d^2 = r*(8*Q^2+4*Q*d+3*d^2) by ring,
      mul_pow, hr]
    ring
  have power (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
      -(c * 5^n) ≤ c*d^n ∧ c*d^n ≤ c * 5^n := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hc, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hd,hu⟩) _) hc
  have a := power 3 (40*Q^3) (by positivity)
  have b := power 4 (15*Q^2) (by positivity)
  have c := power 5 (9*Q) (by positivity)
  have p : 0 ≤ Q - 292 := by linarith
  have margin : 0 ≤ 56*(Q-292)^3 + 39681*(Q-292)^2 + 8821227*(Q-292) + 586574572 := by
    positivity
  rw [e]
  constructor <;> linarith only [a,b,c,margin]

private theorem envelope {C a u v : ℝ} (cs : C^2 - a*C ≤ v)
    (hu : a ≤ 2*u) (test : v ≤ u^2 - a*u) : C ≤ u := by
  by_contra! h
  have := mul_pos (sub_pos.mpr h) (show 0 < C+u-a by linarith)
  linarith

theorem odd_envelope (r C : ℝ) (hr : 8 ≤ r)
    (cs : C^2 - (2*r^2 + 9)*C ≤ (r^4 + r^2 + 4)*(r^2 - 6)) :
    C ≤ r^3 + r^2 - 2*r + 6 := by
  have p : 0 ≤ r-8 := by linarith
  apply envelope cs
  · nlinarith [mul_nonneg p (sq_nonneg r)]
  have t : 0 ≤ 3*(r-8)^3 + 69*(r-8)^2 + 522*(r-8) + 1302 := by positivity
  linarith only [t]

theorem even_envelope (r C : ℝ) (hr : 17 ≤ r)
    (cs : C^2 - (4*r^2 + 2)*C ≤ (r^4 + r^2 + 6)*r^2) :
    C ≤ r^3 + 2*r^2 + 3*r + 1 := by
  have p : 0 ≤ r-17 := by linarith
  apply envelope cs
  · linarith [show 0 ≤ r^3 by positivity]
  have t : 0 ≤ (r-17)^4 + 68*(r-17)^3 + 1733*(r-17)^2 + 19618*(r-17) + 83231 := by
    positivity
  linarith only [t]

private theorem product_lower {r y a b : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y)
    (h : r^2 + a ≤ y^2) (margin : 2*b*r^2 + b^2 ≤ a*r^2) :
    r^2 + b ≤ r*y := by
  by_contra! bad
  have := mul_pos (sub_pos.mpr bad) (show 0 < r^2 + b + r*y by
    linarith [mul_nonneg hr hy])
  linarith only [this, margin, mul_le_mul_of_nonneg_left h (sq_nonneg r)]

set_option maxHeartbeats 800000 in
/-- Here z = 2m+2. The two positive polynomials in r-8 give the slack
after accounting for all N sign errors. -/
theorem odd_margins (z r s C L : ℝ) (hr : 8 ≤ r) (hz : 8 ≤ z)
    (hlo : z^2 + 3 ≤ r^2) (hhi : r^2 + 8 ≤ (z+1)^2) (hs : 0 ≤ s)
    (hsq : s^2 = r^2 - 3) (hc : 0 ≤ C) (hC : C ≤ r^3 + r^2 - 2*r + 6)
    (hl : 0 ≤ L) (hL : L + 6*C ≤ 6*(r^4 + r^2 + 4)) :
    let T := (r*(8*(r^2)^2) + 3*(r*(4*r^2)) + 9*(r*3))*(r^2 + 1 - s)
      - (r*(4*r^2))*(2*C) - r*3*L
    (z-2)*(8*(r^2)^3) + (r^4 + r^2 + 4)*69 < T ∧
      T < z*(8*(r^2)^3) - (r^4 + r^2 + 4)*69 := by
  dsimp only
  have p : 0 ≤ r-8 := by linarith
  have rp : 0 ≤ r := by linarith
  have sp : 0 ≤ 8*r^4 + 12*r^2 + 27 := by positivity
  have zp : 0 ≤ 8*r^5 := by positivity
  constructor
  · have u := mul_le_mul_of_nonneg_left
      (show r*s ≤ r^2-3/2 by linarith only [hsq, sq_nonneg (r-s)]) sp
    have v := mul_le_mul_of_nonneg_left hC
      (show 0 ≤ 8*r^3 - 18*r by nlinarith [mul_nonneg p (sq_nonneg r)])
    have w := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3*r by positivity)
    have t := mul_le_mul_of_nonneg_right
      (show r*z ≤ r^2-3/2 by linarith only [hlo, sq_nonneg (r-z)]) zp
    have gap : 0 < 6*(r-8)^5 + 205*(r-8)^4 + 2711*(r-8)^3 +
        16950*(r-8)^2 + 47711*(r-8) + 83225/2 := by positivity
    linarith only [u,v,w,t,gap]
  have rz := product_lower (b := 15/4) rp (by linarith) hhi (by nlinarith)
  have rs := product_lower (a := -3) (b := -2) rp hs (by linarith) (by nlinarith)
  have gap : 0 < 10*(r-8)^5 + 327*(r-8)^4 + 4025*(r-8)^3 +
      22166*(r-8)^2 + 46725*(r-8) + 3934 := by positivity
  linarith only [gap, mul_le_mul_of_nonneg_right rz zp, mul_le_mul_of_nonneg_left rs sp,
    show 0 ≤ 8*r^3*C by positivity, show 0 ≤ 3*r*L by positivity]

set_option maxHeartbeats 800000 in
/-- With z = 4m+4 the main term is halved by the baseline red miss. -/
theorem even_margins (z r s C L : ℝ) (hr : 17 ≤ r) (hz : 16 ≤ z)
    (hlo : z^2 + 36 ≤ r^2) (hhi : r^2 + 22 ≤ (z+2)^2) (hs : 0 ≤ s)
    (hsq : s^2 = r^2 - 5) (hc : 0 ≤ C) (hC : C ≤ r^3 + 2*r^2 + 3*r + 1)
    (hl : 0 ≤ L) (hL : L + 6*C ≤ 12*(r^4 + r^2 + 6)) :
    let T := (r*(8*(r^2)^2) + 5*(r*(4*r^2)) + 25*(r*3))*(r^2 + 1 - s)
      - (r*(4*r^2))*(r^4 + r^2 + 6 + 2*C) - r*3*L
    (z/2-2)*(8*(r^2)^3) + (r^4 + r^2 + 6)*316 < T ∧
      T < (z/2)*(8*(r^2)^3) - (r^4 + r^2 + 6)*316 := by
  dsimp only
  have p : 0 ≤ r-17 := by linarith
  have rp : 0 ≤ r := by linarith
  have sp : 0 ≤ 8*r^4 + 20*r^2 + 75 := by positivity
  have zp : 0 ≤ 8*r^5 := by positivity
  constructor
  · have u := mul_le_mul_of_nonneg_left
      (show r*s ≤ r^2-5/2 by linarith only [hsq, sq_nonneg (r-s)]) sp
    have v := mul_le_mul_of_nonneg_left hC
      (show 0 ≤ 8*r^3 - 18*r by nlinarith [mul_nonneg p (sq_nonneg r)])
    have w := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3*r by positivity)
    have t := mul_le_mul_of_nonneg_right
      (show r*z ≤ r^2-18 by linarith only [hlo, sq_nonneg (r-z)]) zp
    have gap : 0 < 44*(r-17)^5 + 3418*(r-17)^4 + 105327*(r-17)^3 +
        1606298*(r-17)^2 + 12091416*(r-17) + 71605445/2 := by positivity
    linarith only [u,v,w,t,gap]
  have rz := product_lower (b := 43/4) rp (by linarith) hhi (by nlinarith)
  have rs := product_lower (a := -5) (b := -8/3) rp hs (by linarith) (by nlinarith)
  have gap : 0 < 19*(r-17)^5 + 3893/3*(r-17)^4 + 99781/3*(r-17)^3 +
      1137896/3*(r-17)^2 + 1626621*(r-17) + 108088/3 := by positivity
  linarith only [gap, mul_le_mul_of_nonneg_right rz zp, mul_le_mul_of_nonneg_left rs sp,
    show 0 ≤ 8*r^3*C by positivity, show 0 ≤ 3*r*L by positivity]

set_option maxHeartbeats 600000 in
theorem odd_band (F : Graph N q 0) (m : ℕ) (hm : 3 ≤ m)
    (hlo : (2*m+2)^2 + 3 ≤ q) (hhi : q ≤ (2*m+3)^2 - 8) : False := by
  let r := Real.sqrt q
  let s := Real.sqrt (q - 3 : ℝ)
  let z : ℝ := 2*m+2
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : 8 ≤ z := by unfold z; linarith
  have rr : r^2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have low : z^2 + 3 ≤ r^2 := by rw [rr]; unfold z; exact_mod_cast hlo
  have high : r^2 + 8 ≤ (z+1)^2 := by
    have e : (q : ℝ) + 8 ≤ (2*(m : ℝ)+3)^2 := by
      exact_mod_cast (show q + 8 ≤ (2*m+3)^2 by omega)
    unfold z
    linarith
  have hr : 8 ≤ r := by nlinarith
  have hq : (56 : ℝ) ≤ q := by nlinarith
  have ss : s^2 = r^2 - 3 := by rw [rr]; exact Real.sq_sqrt (by linarith)
  have order : (N : ℝ) = r^4 + r^2 + 4 := by
    have e := F.order_real
    norm_num [d] at e
    rw [show r^4 = (r^2)^2 by ring, rr]
    linarith only [e]
  have cs := F.odd_cs
  rw [order, ← rr] at cs
  have cap := odd_envelope r _ hr cs
  obtain ⟨hl,hu⟩ := F.traceAEE
  rw [order] at hu
  norm_num at hu
  have margins := odd_margins z r s F.core.card _ hr hz low high
    (Real.sqrt_nonneg _) ss (Nat.cast_nonneg _) cap hl hu
  have large : 69 < 8*(q : ℝ)^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 56) hq 3]
  apply F.exclude (m+1) (r*(8*q^2)) (r*(4*q)) (r*3) (8*q^3) 69 (by norm_num) large
  · norm_num [d]
    exact EvenT2.Graph.taylor_bounds q r 69 hq rr (by norm_num)
  all_goals
    rw [F.moment_eq, order]
    norm_num [shift, d]
    dsimp only [z, s] at margins
    rw [← rr] at margins ⊢
    linarith only [margins]

set_option maxHeartbeats 600000 in
theorem even_band (F : Graph N q 1) (m : ℕ) (hm : 3 ≤ m)
    (hlo : (4*m+4)^2 + 36 ≤ q) (hhi : q ≤ (4*m+6)^2 - 22) : False := by
  let r := Real.sqrt q
  let s := Real.sqrt (q - 5 : ℝ)
  let z : ℝ := 4*m+4
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : 16 ≤ z := by unfold z; linarith
  have rr : r^2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have low : z^2 + 36 ≤ r^2 := by rw [rr]; unfold z; exact_mod_cast hlo
  have high : r^2 + 22 ≤ (z+2)^2 := by
    have e : (q : ℝ) + 22 ≤ (4*(m : ℝ)+6)^2 := by
      exact_mod_cast (show q + 22 ≤ (4*m+6)^2 by omega)
    unfold z
    linarith
  have hr : 17 ≤ r := by nlinarith
  have hq : (292 : ℝ) ≤ q := by nlinarith
  have ss : s^2 = r^2 - 5 := by rw [rr]; exact Real.sq_sqrt (by linarith)
  have order : (N : ℝ) = r^4 + r^2 + 6 := by
    have e := F.order_real
    norm_num [d] at e
    rw [show r^4 = (r^2)^2 by ring, rr]
    linarith only [e]
  have cs := F.even_cs
  rw [order, ← rr] at cs
  have cap := even_envelope r _ hr cs
  obtain ⟨hl,hu⟩ := F.traceAEE
  rw [order] at hu
  norm_num at hu
  have margins := even_margins z r s F.core.card _ hr hz low high
    (Real.sqrt_nonneg _) ss (Nat.cast_nonneg _) cap hl hu
  have large : 316 < 8*(q : ℝ)^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 292) hq 3]
  apply F.exclude (m+1) (r*(8*q^2)) (r*(4*q)) (r*3) (8*q^3) 316 (by norm_num) large
  · norm_num [d]
    exact five_error q r hq rr
  all_goals
    rw [F.moment_eq, order]
    norm_num [shift, d]
    dsimp only [z, s] at margins
    rw [← rr] at margins ⊢
    linarith only [margins]

end
end Graph
end BookOffsets

theorem r_c4_book_odd_t2_band_le (m q : ℕ) (hm : 3 ≤ m) (hodd : Odd q)
    (hlo : (2*m+2)^2 + 3 ≤ q) (hhi : q ≤ (2*m+3)^2 - 8) :
    C4BookGraph (q^2 + q + 4) (q^2 - q + 2) → False :=
  fun G => (BookOffsets.ofBook (N := q^2 + q + 4) (q := q) (b := 0)
    rfl (by nlinarith) (.inl ⟨rfl,hodd⟩) G).odd_band m hm hlo hhi

theorem r_c4_book_even_t4_band_le (m q : ℕ) (hm : 3 ≤ m) (heven : Even q)
    (hlo : (4*m+4)^2 + 36 ≤ q) (hhi : q ≤ (4*m+6)^2 - 22) :
    C4BookGraph (q^2 + q + 6) (q^2 - q + 4) → False :=
  fun G => (BookOffsets.ofBook (N := q^2 + q + 6) (q := q) (b := 1)
    rfl (by nlinarith) (.inr ⟨rfl,heven⟩) G).even_band m hm hlo hhi

theorem r_c4_b4694_le_4834 : C4BookGraph 4834 4694 → False :=
  r_c4_book_odd_t2_band_le 3 69 (by decide) (by decide) (by decide) (by decide)

theorem r_c4_b4972_le_5116 : C4BookGraph 5116 4972 → False :=
  r_c4_book_odd_t2_band_le 3 71 (by decide) (by decide) (by decide) (by decide)

theorem r_c4_b5258_le_5406 : C4BookGraph 5406 5258 → False :=
  r_c4_book_odd_t2_band_le 3 73 (by decide) (by decide) (by decide) (by decide)

theorem r_c4_b10508_le_10716 : C4BookGraph 10716 10508 → False :=
  r_c4_book_odd_t2_band_le 4 103 (by decide) (by decide) (by decide) (by decide)

theorem r_c4_b84976_le_85562 : C4BookGraph 85562 84976 → False :=
  r_c4_book_even_t4_band_le 3 292 (by decide) (by decide) (by decide) (by decide)

theorem r_c4_b4192260_le_4196358 : C4BookGraph 4196358 4192260 → False :=
  r_c4_book_even_t4_band_le 10 2048 (by decide) (by decide) (by decide) (by decide)

open Filter Topology

namespace BookOffsets

/-! In the index k, each band begins at a(m+1)²+c and contains a(m+1)-w
terms. The difference from half of one full block is constant. -/

def start (a c m : ℕ) := a*(m+1)^2 + c

open scoped Classical in
noncomputable def blocks (a c w n : ℕ) : Finset ℕ :=
  (range n).filter fun k => ∃ m : ℕ, 3 ≤ m ∧
    start a c m ≤ k ∧ k+w < start a c m + a*(m+1)

variable {a c w n k : ℕ}

theorem mem_blocks : k ∈ blocks a c w n ↔ k < n ∧ ∃ m : ℕ, 3 ≤ m ∧
    start a c m ≤ k ∧ k+w < start a c m + a*(m+1) := by
  simp [blocks]

open scoped Classical in
private theorem mono_blocks : Monotone (blocks a c w) :=
  fun _ _ h => filter_subset_filter _ (range_mono h)

private theorem start_mono : Monotone (start a c) := by
  intro i j h
  unfold start
  gcongr

private theorem step (a c m : ℕ) :
    start a c (m+1) = start a c m + 2*(a*(m+1)) + a := by
  unfold start
  ring

private theorem block (a c w m : ℕ) (hm : 3 ≤ m) :
    blocks a c w (start a c (m+1)) \ blocks a c w (start a c m) =
      Ico (start a c m) (start a c m + a*(m+1) - w) := by
  ext k
  rw [Finset.mem_sdiff, mem_blocks, mem_blocks, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hk, i, hi, l, u⟩, hn⟩
    have low : start a c m ≤ k := le_of_not_gt fun h => hn ⟨h,i,hi,l,u⟩
    have eq : i = m := by
      rcases lt_trichotomy i m with h | h | h
      · have le := start_mono (a := a) (c := c) (Nat.succ_le_of_lt h)
        rw [step] at le
        omega
      · exact h
      · have le := start_mono (a := a) (c := c) (Nat.succ_le_of_lt h)
        exact False.elim ((not_lt_of_ge (le.trans l)) hk)
    subst i
    exact ⟨low, by omega⟩
  rintro ⟨ha,hb⟩
  rw [step]
  exact ⟨⟨by omega, m, hm, ha, by omega⟩, fun h => (not_lt_of_ge ha) h.1⟩

private theorem count_start (ha : a ≤ 8) (hc : c ≤ 18) (hw : w ≤ 4*a)
    (m : ℕ) (hm : 3 ≤ m) :
    2 * (blocks a c w (start a c m)).card ≤ start a c m ∧
    start a c m ≤ 2 * (blocks a c w (start a c m)).card + 80*m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e : blocks a c w (start a c 3) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨h,i,hi,l,_⟩ := mem_blocks.mp hk
      exact (not_lt_of_ge ((start_mono hi).trans l)) h
    rw [e, card_empty]
    unfold start
    norm_num
    omega
  | succ m hm ih =>
    have sub := mono_blocks (a := a) (c := c) (w := w)
      (start_mono (a := a) (c := c) (Nat.le_succ m))
    have stepCard := congrArg Finset.card (block a c w m hm)
    rw [card_sdiff_of_subset sub, Nat.card_Ico] at stepCard
    have le := card_le_card sub
    have width : w ≤ a*(m+1) := hw.trans (by rw [mul_comm 4]; gcongr; omega)
    simp only [Nat.succ_eq_add_one, step a c m] at le stepCard ⊢
    omega

theorem half_density (ha : 2 ≤ a) (hu : a ≤ 8) (hc : c ≤ 18) (hw : w ≤ 4*a) :
    Tendsto (fun n : ℕ => ((blocks a c w n).card : ℝ) / n) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨u,huε⟩ := exists_nat_gt (26 / ε)
  refine ⟨start a c (u+3), fun n hn => ?_⟩
  have ex : ∃ j, n < start a c (j+1) := by
    refine ⟨n, ?_⟩
    unfold start
    nlinarith [Nat.mul_le_mul_right ((n+1+1)^2) ha]
  let m := Nat.find ex
  have hi : n < start a c (m+1) := Nat.find_spec ex
  have mu : u+3 ≤ m := le_of_not_gt fun h =>
    (not_lt_of_ge ((start_mono (Nat.succ_le_of_lt h)).trans hn)) hi
  have hm : 3 ≤ m := by omega
  have lo : start a c m ≤ n := by
    have h := Nat.find_min ex (show m-1 < m by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact le_of_not_gt h
  have l := (count_start hu hc hw m hm).2
  have r := (count_start hu hc hw (m+1) (by omega)).1
  have left := card_le_card (mono_blocks (a := a) (c := c) (w := w) lo)
  have right := card_le_card (mono_blocks (a := a) (c := c) (w := w) hi.le)
  have step_le : start a c (m+1) ≤ start a c m + 24*m := by
    rw [step]
    have := Nat.mul_le_mul_right (m+1) hu
    omega
  have ub : 2*((blocks a c w n).card : ℝ) ≤ n + 104*(m : ℝ) := by
    exact_mod_cast (show 2*(blocks a c w n).card ≤ n + 104*m by omega)
  have lb : (n : ℝ) ≤ 2*(blocks a c w n).card + 104*(m : ℝ) := by
    exact_mod_cast (show n ≤ 2*(blocks a c w n).card + 104*m by omega)
  have g : 2*(m : ℝ)^2 ≤ n := by
    unfold start at lo
    exact_mod_cast (show 2*m^2 ≤ n by nlinarith [Nat.mul_le_mul_right ((m+1)^2) ha])
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) g
  have ue : 26 < m*ε := (div_lt_iff₀ he).mp
    (huε.trans_le (by exact_mod_cast (show u ≤ m by omega)))
  have err : 104*(m : ℝ) < 2*n*ε := by
    linarith only [mul_lt_mul_of_pos_right ue mp, mul_le_mul_of_nonneg_right g he.le]
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ np]
    linarith only [lb,err]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ np]
  linarith only [ub,err]

end BookOffsets

namespace OddT2

/-- The indices k < n of selected parameters q = 2*k+1. -/
noncomputable def indices (n : ℕ) := BookOffsets.blocks 2 1 4 n

theorem mem_indices {k n : ℕ} : k ∈ indices n ↔ k < n ∧
    ∃ m : ℕ, 3 ≤ m ∧ (2*m+2)^2 + 3 ≤ 2*k+1 ∧ 2*k+1 ≤ (2*m+3)^2 - 8 := by
  rw [indices, BookOffsets.mem_blocks]
  refine and_congr_right fun _ => exists_congr fun m => and_congr_right fun hm => ?_
  rw [Nat.le_sub_iff_add_le (by nlinarith : 8 ≤ (2*m+3)^2)]
  unfold BookOffsets.start
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> nlinarith

theorem bound_of_mem_indices {k n : ℕ} (h : k ∈ indices n) :
    C4BookGraph ((2*k+1)^2 + (2*k+1) + 4) ((2*k+1)^2 - (2*k+1) + 2) → False := by
  obtain ⟨_,m,hm,lo,hi⟩ := mem_indices.mp h
  exact r_c4_book_odd_t2_band_le m _ hm (odd_two_mul_add_one k) lo hi

end OddT2

theorem r_c4_book_odd_t2_density :
    Tendsto (fun n : ℕ => ((OddT2.indices n).card : ℝ) / n) atTop (𝓝 (1/2)) :=
  BookOffsets.half_density (a := 2) (c := 1) (w := 4) (by decide) (by decide) (by decide) (by decide)

namespace EvenT4

/-- The indices k < n of selected parameters q = 2*k. -/
noncomputable def indices (n : ℕ) := BookOffsets.blocks 8 18 26 n

theorem mem_indices {k n : ℕ} : k ∈ indices n ↔ k < n ∧
    ∃ m : ℕ, 3 ≤ m ∧ (4*m+4)^2 + 36 ≤ 2*k ∧ 2*k ≤ (4*m+6)^2 - 22 := by
  rw [indices, BookOffsets.mem_blocks]
  refine and_congr_right fun _ => exists_congr fun m => and_congr_right fun hm => ?_
  rw [Nat.le_sub_iff_add_le (by nlinarith : 22 ≤ (4*m+6)^2)]
  unfold BookOffsets.start
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> nlinarith

theorem bound_of_mem_indices {k n : ℕ} (h : k ∈ indices n) :
    C4BookGraph ((2*k)^2 + (2*k) + 6) ((2*k)^2 - (2*k) + 4) → False := by
  obtain ⟨_,m,hm,lo,hi⟩ := mem_indices.mp h
  exact r_c4_book_even_t4_band_le m _ hm (even_two_mul k) lo hi

end EvenT4

theorem r_c4_book_even_t4_density :
    Tendsto (fun n : ℕ => ((EvenT4.indices n).card : ℝ) / n) atTop (𝓝 (1/2)) :=
  BookOffsets.half_density (a := 8) (c := 18) (w := 26) (by decide) (by decide) (by decide) (by decide)

namespace AllT2

/-- All selected parameters below n, with the extra even term for odd n. -/
noncomputable def indices (n : ℕ) : Finset ℕ :=
  (EvenT2.indices ((n+1)/2)).image (fun k => 2*k) ∪
  (OddT2.indices (n/2)).image (fun k => 2*k+1)

theorem mem_indices {q n : ℕ} : q ∈ indices n ↔
    (∃ k ∈ EvenT2.indices ((n+1)/2), 2*k = q) ∨
    (∃ k ∈ OddT2.indices (n/2), 2*k+1 = q) := by
  simp only [indices, Finset.mem_union, mem_image]

theorem bound_of_mem_indices {q n : ℕ} (h : q ∈ indices n) :
    q < n ∧ 4 ≤ q ∧ (C4BookGraph (q^2 + q + 4) (q^2 - q + 2) → False) := by
  rcases mem_indices.mp h with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
  · obtain ⟨lt,m,_,lo,_⟩ := EvenT2.mem_indices.mp hk
    exact ⟨by omega, by omega, EvenT2.bound_of_mem_indices hk⟩
  obtain ⟨lt,m,hm,lo,_⟩ := OddT2.mem_indices.mp hk
  exact ⟨by omega, by nlinarith, OddT2.bound_of_mem_indices hk⟩

theorem card_indices (n : ℕ) : (indices n).card =
    (EvenT2.indices ((n+1)/2)).card + (OddT2.indices (n/2)).card := by
  unfold indices
  rw [card_union_of_disjoint, card_image_of_injective _ (by intro i j h; dsimp at h; omega),
    card_image_of_injective _ (by intro i j h; dsimp at h; omega)]
  rw [Finset.disjoint_left]
  intro q h g
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  obtain ⟨j,_,hj⟩ := mem_image.mp g
  omega

private theorem scale_half (f : ℕ → ℕ) (d : ℝ) (e : ℕ) (he : e ≤ 1)
    (hf : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (f ((n+e)/2) : ℝ) / n) atTop (𝓝 (d*(1/2))) := by
  let k := fun n : ℕ => (n+e)/2
  have top : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun b => eventually_atTop.2 ⟨2*b, fun n hn => ?_⟩
    unfold k
    omega
  have half : Tendsto (fun n : ℕ => (k n : ℝ)/n) atTop (𝓝 (1/2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u,hu⟩ := exists_nat_gt (1 / ε)
    refine ⟨u+1, fun n hn => ?_⟩
    have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have err : 1 < n*ε := (div_lt_iff₀ hε).mp (hu.trans_le (by exact_mod_cast
      (show u ≤ n by omega)))
    have l : (n : ℝ) ≤ 2*(k n : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2*k n + 1 by unfold k; omega)
    have h : 2*(k n : ℝ) ≤ n + 1 := by
      exact_mod_cast (show 2*k n ≤ n + 1 by unfold k; omega)
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ np]
      linarith
    rw [sub_lt_iff_lt_add, div_lt_iff₀ np]
    linarith
  apply ((hf.comp top).mul half).congr'
  filter_upwards [top.eventually (eventually_ge_atTop 1)] with n hn
  have pos : (k n : ℝ) ≠ 0 := by exact_mod_cast (show k n ≠ 0 by omega)
  change (f (k n) : ℝ) / k n * (k n / (n : ℝ)) = (f (k n) : ℝ) / n
  rw [← mul_div_assoc, div_mul_cancel₀ _ pos]

end AllT2

open AllT2 in
theorem r_c4_book_all_t2_density :
    Tendsto (fun n : ℕ => ((AllT2.indices n).card : ℝ) / n) atTop (𝓝 (3/4)) := by
  have even := scale_half (fun n => (EvenT2.indices n).card) 1 1 (by decide)
    r_c4_book_even_t2_density
  have odd := scale_half (fun n => (OddT2.indices n).card) (1/2) 0 (by decide)
    r_c4_book_odd_t2_density
  simp only [card_indices, Nat.cast_add, add_div]
  simpa only [Nat.add_zero, show (1 : ℝ)*(1/2) + 1/2*(1/2) = 3/4 by norm_num] using even.add odd
