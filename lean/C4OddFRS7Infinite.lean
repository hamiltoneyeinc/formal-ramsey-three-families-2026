import InfiniteC4Books
import C4OddBooks
import C4RegularParity
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.IntervalCases

/-!
# An odd band for quadrilaterals versus books

At order q² + q + 3 the two endpoints missed at each vertex form a
2-regular graph. Counting incidences with its red components controls
the first mixed trace. A polynomial in a translated adjacency matrix
then places the difference of the two sign counts between consecutive
odd integers.
-/

open Finset

namespace OddFRS

structure Graph (N q : ℕ) extends C4BookGraph N (q^2 - q + 1) where
  order : N = q^2 + q + 3
  hq : 5 ≤ q
  odd : Odd q
  degree : ∀ x, (red x).card = q + 1

variable {N q : ℕ}

def ofBook (hq : 5 ≤ q) (odd : Odd q) (G : C4BookGraph (q^2 + q + 3) (q^2 - q + 1)) :
    Graph (q^2 + q + 3) q where
  toC4BookGraph := G
  order := rfl
  hq := hq
  odd := odd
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

/-- Count oriented triangles by the position of their least vertex. -/
theorem triangle_sum :
    ∃ k : ℕ, (∑ x, (G.red x).card) = (∑ x, (G.M x).card) + 3*k := by
  let t (i j k : Fin N) : ℕ := if j ∈ G.red i ∧ k ∈ G.red j ∧ i ∈ G.red k then 1 else 0
  let u (i j k : Fin N) : ℕ := if i < j ∧ i < k then t i j k else 0
  refine ⟨∑ i, ∑ j, ∑ k, u i j k, ?_⟩
  have rot (i j k) : t i j k = u i j k + u j k i + u k i j := by
    by_cases h : j ∈ G.red i ∧ k ∈ G.red j ∧ i ∈ G.red k
    · obtain ⟨a,b,c⟩ := h
      have := G.red_ne a
      have := G.red_ne b
      have := G.red_ne c
      simp only [u, t, a, b, c, and_self, if_true]
      split_ifs <;> omega
    have h' : ¬(k ∈ G.red j ∧ i ∈ G.red k ∧ j ∈ G.red i) := by tauto
    have h'' : ¬(i ∈ G.red k ∧ j ∈ G.red i ∧ k ∈ G.red j) := by tauto
    simp [u, t, h, h', h'']
  have cyc (f : Fin N → Fin N → Fin N → ℕ) :
      ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have total : (∑ i, ∑ j, ∑ k, t i j k) = 3 * ∑ i, ∑ j, ∑ k, u i j k := by
    simp_rw [rot, sum_add_distrib]
    rw [cyc (fun i j k => u j k i), cyc u]
    omega
  rw [← total, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := G.second i (G.red i)
  rw [if_neg (G.loopless i), if_neg (G.loopless i), inter_comm (G.D i)] at h
  have count : (∑ j, ∑ k, t i j k) = ∑ j ∈ G.red i, (G.red j ∩ G.red i).card := by
    rw [← sum_filter_of_ne (s := univ) (p := fun j => j ∈ G.red i)
      (f := fun j => ∑ k, t i j k) (fun j _ hj => by by_contra hn; simp [t, hn] at hj),
      filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun j hj => ?_
    simp only [t, hj, true_and, G.symm (x := _) (y := i), sum_boole, Nat.cast_id]
    congr 1
    ext
    simp
  rw [count]
  unfold M
  omega

variable (F : Graph N q)

theorem two_missing (x) : (F.D x).card = 2 := by
  have h := F.missing_count x
  rw [sum_const_nat (fun y _ => F.degree y), F.degree] at h
  have := F.order
  nlinarith

/-- At these vertices both missing pairs are edges. -/
def core := univ.filter fun x => (F.M x).card = 2

def hitsCore (x) := (F.red x ∩ F.core).card

theorem core_iff {x} : x ∈ F.core ↔ (F.M x).card = 2 := by simp [core]

theorem m_eq (x) : (F.M x).card = if x ∈ F.core then 2 else 0 := by
  have := F.splitD x
  have := F.two_missing x
  obtain ⟨k, hk⟩ := F.m_parity x
  rw [F.degree] at hk
  obtain ⟨i,hi⟩ := F.odd
  simp only [F.core_iff]
  split <;> omega

theorem core_congr : ∃ k, N * (q + 1) = 2 * F.core.card + 3 * k := by
  obtain ⟨k,h⟩ := F.triangle_sum
  simp only [F.m_eq, F.degree, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [Nat.cast_id] at h
  exact ⟨k, by omega⟩

theorem core_red {x} (hx : x ∈ F.core) :
    F.red x ∩ F.core = F.M x ∧ F.D x = F.M x := by
  have split := F.splitD x
  rw [F.core_iff.mp hx, F.two_missing] at split
  have hq : (F.Q x).card = 0 := by omega
  refine ⟨?_, (eq_of_subset_of_card_le (show F.M x ⊆ F.D x from inter_subset_right)
    (by rw [F.two_missing, F.core_iff.mp hx])).symm⟩
  ext y
  constructor
  · rintro h
    obtain ⟨ry, sy⟩ := mem_inter.mp h
    by_contra ny
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (F.M y).card by rw [F.core_iff.mp sy]; decide)
    have h := F.transport ry ny hz
    rw [F.degree, F.degree, card_eq_zero.mp hq, empty_inter, card_empty] at h
    omega
  · intro h
    refine mem_inter.mpr ⟨(mem_inter.mp h).1, ?_⟩
    have u := card_pos.mpr (show (F.M y).Nonempty from ⟨x, F.symM.mp h⟩)
    rw [F.m_eq] at u
    split at u <;> simp_all only [lt_self_iff_false]

theorem core_hits {x} (hx : x ∈ F.core) : F.hitsCore x = 2 := by
  rw [hitsCore, (F.core_red hx).1, F.core_iff.mp hx]

theorem core_defect (x) :
    F.D x ∩ F.core = if x ∈ F.core then F.D x else ∅ := by
  have sub {u v} (hu : u ∈ F.core) (hv : v ∈ F.D u) : v ∈ F.core := by
    rw [(F.core_red hu).2, ← (F.core_red hu).1] at hv
    exact (mem_inter.mp hv).2
  split
  · rename_i h; exact inter_eq_left.mpr fun _ => sub h
  · rename_i h
    exact eq_empty_iff_forall_notMem.mpr fun _ hz =>
      h (sub (mem_inter.mp hz).2 (F.symD.mp (mem_inter.mp hz).1))

theorem core_second (x) :
    ∑ y ∈ F.red x, F.hitsCore y = F.core.card + if x ∈ F.core then q - 2 else 0 := by
  have h := F.second x F.core
  rw [F.core_defect, F.degree] at h
  have := F.hq
  unfold hitsCore
  split <;> rename_i hx <;> simp [hx, F.two_missing] at h <;> omega

theorem core_cap (x) : F.hitsCore x ≤ (q + 1) / 2 := by
  have hq := F.hq
  by_cases hx : x ∈ F.core
  · rw [F.core_hits hx]; omega
  let S := F.red x ∩ F.core
  let T := F.red x \ F.core
  have lo := sum_le_sum (s := S) (f := fun _ => 1)
    (g := fun y => (F.red y ∩ T).card) fun y hy => by
      obtain ⟨ry, sy⟩ := mem_inter.mp hy
      have nd : y ∉ F.D x := by
        intro h
        have := card_pos.mpr (show (F.M x).Nonempty from ⟨y, mem_inter.mpr ⟨ry, h⟩⟩)
        rw [F.m_eq, if_neg hx] at this
        omega
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (F.red y ∩ F.red x).card by
        rw [F.memD] at nd
        have := F.red_ne ry
        omega)
      obtain ⟨zy,zx⟩ := mem_inter.mp hz
      exact card_pos.mpr ⟨z, mem_inter.mpr ⟨zy, mem_sdiff.mpr ⟨zx, fun sz =>
        F.no_common (mem_inter.mp ((F.core_red sy).1 ▸
          (mem_inter.mpr ⟨zy,sz⟩ : z ∈ F.red y ∩ F.core) : z ∈ F.M y)).2
            (F.symm.mp ry) (F.symm.mp zx)⟩⟩⟩
  have hi := sum_le_sum (s := T) (f := fun y => (F.red y ∩ S).card)
    (g := fun _ => 1) fun y hy =>
      (card_le_card (inter_subset_inter (Subset.refl _) (show S ⊆ F.red x from
        inter_subset_left))).trans (F.c4 (F.red_ne (mem_sdiff.mp hy).1))
  rw [F.exchange] at lo
  have eq : T.card + S.card = q + 1 := (card_sdiff_add_card_inter _ _).trans (F.degree x)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at lo hi
  change S.card ≤ (q + 1) / 2
  omega

theorem core_moments (h : 6 ≤ q) :
    (∑ x ∈ F.coreᶜ, F.hitsCore x) = F.core.card * (q - 1) ∧
    (∑ x ∈ F.coreᶜ, F.hitsCore x ^ 2) = F.core.card * (F.core.card + (q - 6)) := by
  have a : (∑ x, F.hitsCore x) = F.core.card * (q + 1) := by
    unfold hitsCore
    rw [F.exchange]
    simp [F.degree]
  have b : (∑ x, F.hitsCore x ^ 2) = F.core.card * (F.core.card + (q - 2)) := by
    calc
      _ = ∑ x, ∑ _y ∈ F.red x ∩ F.core, F.hitsCore x := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, hitsCore, sq]
      _ = ∑ y ∈ F.core, ∑ x ∈ F.red y, F.hitsCore x := sum_comm' fun x y => by
        simp only [mem_univ, true_and, mem_inter, F.symm (x := x) (y := y)]
      _ = _ := sum_const_nat fun y hy => by rw [F.core_second, if_pos hy]
  rw [← sum_add_sum_compl F.core, sum_const_nat (fun x hx => F.core_hits hx)] at a
  rw [← sum_add_sum_compl F.core, sum_const_nat (m := 4) (fun x hx => by
    rw [F.core_hits hx]; rfl)] at b
  rw [show q + 1 = 2 + (q - 1) by omega, mul_add] at a
  rw [show F.core.card + (q - 2) = 4 + (F.core.card + (q - 6)) by omega, mul_add] at b
  exact ⟨Nat.add_left_cancel a, Nat.add_left_cancel b⟩

theorem core_cs_bound (h : 6 ≤ q) :
    (F.core.card : ℝ)^2 - (2 * q + 8) * F.core.card ≤ (N : ℝ) * (q - 6) := by
  obtain ⟨a,b⟩ := F.core_moments h
  have cs := sq_sum_le_card_mul_sum_sq (s := F.coreᶜ) (f := F.hitsCore)
  rw [a,b, Nat.cast_id, card_compl, Fintype.card_fin] at cs
  have sub : F.core.card ≤ N := by simpa using card_le_univ F.core
  have hc : ((F.core.card : ℝ) * (q - 1 : ℝ)) ^ 2 ≤
      ((N : ℝ) - F.core.card) * (F.core.card * (F.core.card + ((q : ℝ) - 6))) := by
    have c := Nat.cast_le (α := ℝ) |>.mpr cs
    push_cast [Nat.cast_sub sub, Nat.cast_sub h, Nat.cast_sub (show 1 ≤ q by omega)] at c
    exact c
  have e : (N : ℝ) = (q : ℝ)^2 + q + 3 := by exact_mod_cast F.order
  rcases Nat.eq_zero_or_pos F.core.card with hz | hp
  · have : (6 : ℝ) ≤ q := by exact_mod_cast h
    rw [hz, Nat.cast_zero, mul_zero, zero_pow (by decide), sub_zero]
    exact mul_nonneg (by positivity) (by linarith)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < F.core.card by exact_mod_cast hp)
  rw [e] at hc ⊢
  linarith only [hc]

theorem core_le_20_at_7 (H : Graph 59 7) : H.core.card ≤ 20 := by
  obtain ⟨a,b⟩ := H.core_moments (by decide)
  obtain ⟨k,hk⟩ := H.core_congr
  have le (i) (_ : i ∈ H.coreᶜ) : H.hitsCore i ^ 2 ≤ 4 * H.hitsCore i := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (H.core_cap i)
  have bd := sum_le_sum le
  rw [b, ← mul_sum, a] at bd
  have small : H.core.card ≤ 23 := by nlinarith
  by_contra! h
  have eq : H.core.card = 23 := by omega
  have sat := (sum_eq_sum_iff_of_le le).mp (by rw [b, ← mul_sum, a, eq]; decide)
  have div : 4 ∣ ∑ i ∈ H.coreᶜ, H.hitsCore i := by
    refine dvd_sum fun i hi => ?_
    have t := sat i hi
    have d : H.hitsCore i ≤ 4 := H.core_cap i
    interval_cases H.hitsCore i <;> norm_num at *
  rw [a, eq] at div
  exact (by decide : ¬ 4 ∣ 23 * (7 - 1 : ℕ)) div

theorem core_le_33_at_9 (H : Graph 93 9) : H.core.card ≤ 33 := by
  obtain ⟨k,hk⟩ := H.core_congr
  have h := H.core_cs_bound (by decide)
  norm_num at h
  have : (H.core.card : ℝ) < 35 := by nlinarith
  have : H.core.card < 35 := by exact_mod_cast this
  omega

open Matrix Unitary

noncomputable section

local notation "V" => Fin N
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

def entry (S : V → Finset V) : Mat :=
  Matrix.of fun i j => if j ∈ S i then 1 else 0

def J : Mat := Matrix.of fun _ _ => 1

def shift (q : ℕ) : ℝ := q + 1 - Real.sqrt (q - 2)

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

theorem JE : J * E F = (2 : ℝ) • J :=
  (entry_J _ F.symD 2 (fun i => by rw [F.two_missing]; norm_num)).2

include F in
theorem cN : c N q * N = shift q := by
  have hn : 0 < N := by have := F.order; omega
  exact div_mul_cancel₀ _ (by positivity)

include F in
theorem shift_identity : 1 - 2 * ((q : ℝ) + 1) * c N q + c N q ^ 2 * N = 0 := by
  have hn : 0 < N := by have := F.order; omega
  have hq : (5 : ℝ) ≤ q := by exact_mod_cast F.hq
  have e : (N : ℝ) = (q : ℝ)^2 + q + 3 := by exact_mod_cast F.order
  apply mul_right_cancel₀ (show (N : ℝ) ≠ 0 by positivity)
  have t := Real.sq_sqrt (show (0 : ℝ) ≤ q - 2 by linarith)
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
    -2 ≤ (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ∧
      (q : ℝ) - (hermitian F).eigenvalues i ^ 2 ≤ 2 := by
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
    filter_mem_eq_inter, inter_eq_right.mpr sub, F.two_missing, squareB] at hk
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    E, entry, Matrix.of_apply, if_neg dn, sub_zero, abs_le] at hk
  norm_num at hk
  constructor <;> linarith

theorem traceJ : (J (N := N)).trace = (N : ℝ) := by simp [Matrix.trace, J]

theorem traceA : (A F).trace = 0 := by
  simp [Matrix.trace, A, entry, F.loopless]

theorem traceAE : (A F * E F).trace = 2 * F.core.card := by
  have h (x) : (A F * E F) x x = if x ∈ F.core then 2 else 0 := by
    unfold A E
    rw [entry_mul _ _ F.symD]
    change ((F.M x).card : ℝ) = _
    rw [F.m_eq]
    split <;> norm_num
  simp only [Matrix.trace, Matrix.diag_apply, h, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul, mul_comm]

theorem defect_edges (i) :
    ∑ y ∈ F.D i, (F.red y ∩ F.D i).card ≤ if i ∈ F.core then 0 else 2 := by
  split
  · rename_i hi
    have empty (y) (hy : y ∈ F.D i) : F.red y ∩ F.D i = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have dz := (mem_inter.mp hz).2
      rw [(F.core_red hi).2] at dz
      exact F.no_common hy (mem_inter.mp dz).1 (mem_inter.mp hz).1
    rw [sum_eq_zero (fun y hy => by rw [empty y hy]; rfl)]
  have b := sum_le_sum (s := F.D i) (f := fun y => (F.red y ∩ F.D i).card)
    (g := fun _ => 1) fun y hy => by
      have sub : F.red y ∩ F.D i ⊆ (F.D i).erase y := fun z hz =>
        mem_erase.mpr ⟨F.red_ne (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      have h := card_le_card sub
      rwa [card_erase_of_mem hy, F.two_missing] at h
  simpa [F.two_missing] using b

theorem traceAEE :
    0 ≤ (A F * E F * E F).trace ∧ (A F * E F * E F).trace ≤ 2 * ((N : ℝ) - F.core.card) := by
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
    (g := fun i => if i ∈ F.core then 0 else 2) fun i _ => by
      have := defect_edges F i
      split_ifs at * <;> exact_mod_cast this
  have hs : F.core.card ≤ N := by simpa using card_le_univ F.core
  rw [sum_ite, sum_const, sum_const, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h
  simp only [nsmul_eq_mul, mul_zero, zero_add, Nat.cast_sub hs] at h
  linarith

def moment (a b t : ℝ) (X Y : Mat) : ℝ :=
  a * X.trace + b * (X * Y).trace + t * (X * Y * Y).trace

theorem moment_eq (a b t : ℝ) :
    moment a b t F.B F.E =
      2 * b * F.core.card + t * (F.A * F.E * F.E).trace - (a + 2*b + 4*t) * shift q := by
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
within Ne of an odd multiple of R. -/
theorem sign_count (m : ℕ) (R e : ℝ) (he : 0 ≤ e) (hr : e < R) (f : V → ℝ)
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

theorem exclude (m : ℕ) (a b t R e : ℝ) (he : 0 ≤ e) (hr : e < R)
    (bounds : ∀ d : ℝ, -2 ≤ d → d ≤ 2 →
      (R-e)^2 ≤ (q-d)*(a+b*d+t*d^2)^2 ∧ (q-d)*(a+b*d+t*d^2)^2 ≤ (R+e)^2)
    (lo : (2 * (m : ℝ) - 1) * R + N * e < -moment a b t F.B F.E)
    (hi : -moment a b t F.B F.E < (2 * (m : ℝ) + 1) * R - N * e) : False := by
  rw [F.sum_poly] at lo hi
  refine sign_count m R e he hr _ (fun i => ?_) lo hi ?_
  · rw [poly_sq]
    exact bounds _ (F.support i).1 (F.support i).2
  obtain ⟨u,hu⟩ := F.odd
  rw [F.order, hu]
  exact ⟨2*u^2 + 3*u + 2, by ring⟩

theorem seven (H : Graph 59 7) : False := by
  apply H.exclude 1 1116 83 9 (5907/2) (13/2) (by norm_num) (by norm_num)
  · intro d hd hu
    norm_num
    have low : 0 ≤ d+2 := by linarith
    have high : 0 ≤ 2-d := by linarith
    constructor
    · have h := mul_nonneg high (show 0 ≤ 81*(d+1)^4 + 765*(d+2)*(d+1)^2 +
          11951*(d+1)^2 + 3200*(d+1-1/10)^2 + 132 by positivity)
      linarith only [h]
    have h := mul_nonneg low (show 0 ≤ 81*(d-1)^4 + 1089*(d+2)*(d-1)^2 +
        9683*(d-1)^2 + 4820*(d-1-1/10)^2 by positivity)
    linarith only [h, high]
  all_goals
    rw [H.moment_eq]
    norm_num [shift]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hn := Real.sqrt_nonneg (5 : ℝ)
    have sl : 2 ≤ Real.sqrt 5 := by nlinarith
    have su : Real.sqrt 5 ≤ 23/10 := by nlinarith
    obtain ⟨hl, hu⟩ := H.traceAEE
    have hc : (H.core.card : ℝ) ≤ 20 := by exact_mod_cast H.core_le_20_at_7
    have hz : (0 : ℝ) ≤ H.core.card := Nat.cast_nonneg _
    norm_num at hu
    linarith

theorem nine (H : Graph 93 9) : False := by
  apply H.exclude 1 826 47 4 2478 3 (by norm_num) (by norm_num)
  · intro d hd hu
    norm_num
    have low : 0 ≤ d+2 := by linarith
    have high : 0 ≤ 2-d := by linarith
    constructor
    · have h := mul_nonneg high (show 0 ≤ 16*(d+1)^4 + 200*(d+2)*(d+1)^2 +
          160*(d+1)^2 + 4905*(d+1-1/10)^2 by positivity)
      linarith only [h, low]
    have h := mul_nonneg low (show 0 ≤ 16*(d-1)^4 + 264*(d+2)*(d-1)^2 +
        757*(d-1)^2 + 4180*(d-1-1/8)^2 + 438 by positivity)
    linarith only [h, low]
  all_goals
    rw [H.moment_eq]
    norm_num [shift]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    have hn := Real.sqrt_nonneg (7 : ℝ)
    have sl : 5/2 ≤ Real.sqrt 7 := by nlinarith
    have su : Real.sqrt 7 ≤ 3 := by nlinarith
    obtain ⟨hl, hu⟩ := H.traceAEE
    have hc : (H.core.card : ℝ) ≤ 33 := by exact_mod_cast H.core_le_33_at_9
    have hz : (0 : ℝ) ≤ H.core.card := Nat.cast_nonneg _
    norm_num at hu
    linarith

/-- Scale the degree-five Taylor polynomial by √q. Its square differs
from 64q⁶ only in terms of degree at least three in the defect. -/
theorem uniform_error (Q r : ℝ) (hq : 25 ≤ Q) (hr : r^2 = Q)
    (d : ℝ) (hd : -2 ≤ d) (hu : d ≤ 2) :
    (8*Q^3 - 22)^2 ≤ (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ∧
    (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 ≤ (8*Q^3 + 22)^2 := by
  have pos : 0 ≤ Q := by linarith
  have e : (Q-d)*(r*(8*Q^2)+r*(4*Q)*d+r*3*d^2)^2 =
      64*Q^6 - 40*Q^3*d^3 - 15*Q^2*d^4 - 9*Q*d^5 := by
    rw [show r*(8*Q^2)+r*(4*Q)*d+r*3*d^2 = r*(8*Q^2+4*Q*d+3*d^2) by ring,
      mul_pow, hr]
    ring
  have power (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
      -(c * 2^n) ≤ c*d^n ∧ c*d^n ≤ c * 2^n := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hc, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hd,hu⟩) _) hc
  have a := power 3 (40*Q^3) (by positivity)
  have b := power 4 (15*Q^2) (by positivity)
  have c := power 5 (9*Q) (by positivity)
  have h : 0 ≤ Q - 25 := by linarith
  have margin : 0 ≤ 32*(Q-25)^3 + 2160*(Q-25)^2 + 47712*(Q-25) + 342316 := by
    positivity
  rw [e]
  constructor <;> linarith only [a,b,c,margin]

theorem core_envelope (r C : ℝ) (hr : 5 ≤ r)
    (cs : C^2 - (2*r^2 + 8)*C ≤ (r^4 + r^2 + 3)*(r^2 - 6)) :
    C ≤ r^3 + r^2 - 2*r + 5 := by
  have pos : 0 ≤ r-5 := by linarith
  have a : 0 < (r-5)^3 + 15*(r-5)^2 + 73*(r-5) + 116 := by positivity
  have b : 0 < 2*(r-5)^3 + 29*(r-5)^2 + 136*(r-5) + 208 := by positivity
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h)
    (show 0 < C + (r^3 + r^2 - 2*r + 5) - (2*r^2 + 8) by linarith only [a,h])
  linarith only [cs,b,hh]

set_option maxHeartbeats 800000 in
/-- With z = 2m+1, the band gives z ≤ r and r² + 9 ≤ (z+1)².
The margins below are polynomials in r-5 with positive coefficients. -/
theorem band_margins (z r s C L : ℝ) (hr : 5 ≤ r) (hz : 5 ≤ z) (hzr : z ≤ r)
    (hband : r^2 + 9 ≤ (z+1)^2) (hs : 0 ≤ s) (hsq : s^2 = r^2 - 2)
    (hc : 0 ≤ C) (hC : C ≤ r^3 + r^2 - 2*r + 5)
    (hl : 0 ≤ L) (hL : L ≤ 2*(r^4 + r^2 + 3 - C)) :
    let T := (r*(8*(r^2)^2) + 2*(r*(4*r^2)) + 4*(r*3))*(r^2 + 1 - s)
      - 2*(r*(4*r^2))*C - r*3*L
    (z-2)*(8*(r^2)^3) + (r^4 + r^2 + 3)*22 < T ∧
      T < z*(8*(r^2)^3) - (r^4 + r^2 + 3)*22 := by
  dsimp only
  have pos : 0 ≤ r-5 := by linarith
  have rp : 0 < r := by linarith
  have sp : 0 ≤ 8*r^4 + 8*r^2 + 12 := by positivity
  constructor
  · have u := mul_le_mul_of_nonneg_left
      (show r*s ≤ r^2-1 by nlinarith only [hsq, sq_nonneg (r-s)]) sp
    have v := mul_le_mul_of_nonneg_left hC
      (show 0 ≤ 8*r^3 - 6*r by nlinarith [mul_nonneg pos (sq_nonneg r)])
    have w := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3*r by positivity)
    have t := mul_le_mul_of_nonneg_right hzr (show 0 ≤ 8*r^6 by positivity)
    have p : 0 < 2*(r-5)^5 + 50*(r-5)^4 + 480*(r-5)^3 +
        2162*(r-5)^2 + 4394*(r-5) + 2866 := by positivity
    linarith only [u,v,w,t,p]
  have rz : r^2 - r + 4 ≤ r*z := by
    have b := mul_le_mul_of_nonneg_left hband (sq_nonneg r)
    by_contra! h
    have w := mul_pos (sub_pos.mpr h) (show 0 < r^2 + 4 + r*(z+1) by positivity)
    nlinarith only [b,w,hr]
  have u := mul_le_mul_of_nonneg_left
    (show r^2-2 ≤ r*s by nlinarith [mul_nonneg hs (show 0 ≤ r-s by nlinarith)]) sp
  have v := mul_le_mul_of_nonneg_right rz (show 0 ≤ 8*r^5 by positivity)
  have w : 0 ≤ 8*r^3*C := by positivity
  have t : 0 ≤ r*3*L := by positivity
  have p : 0 < 16*(r-5)^5 + 370*(r-5)^4 + 3380*(r-5)^3 +
      15174*(r-5)^2 + 33228*(r-5) + 27950 := by positivity
  linarith only [u,v,w,t,p]

include F in
theorem band (m : ℕ) (hm : 2 ≤ m)
    (hlo : (2*m+1)^2 ≤ q) (hhi : q ≤ 4*m^2 + 8*m - 5) : False := by
  let r := Real.sqrt q
  let s := Real.sqrt (q - 2 : ℝ)
  let z : ℝ := 2*m+1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : 5 ≤ z := by unfold z; linarith
  have b : z^2 ≤ (q : ℝ) := by unfold z; exact_mod_cast hlo
  have hq : (25 : ℝ) ≤ q := by nlinarith
  have b' : (q : ℝ) + 5 ≤ 4*(m : ℝ)^2 + 8*m := by
    have : q + 5 ≤ 4*m^2 + 8*m := by omega
    exact_mod_cast this
  have rr : r^2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have rz : z ≤ r := by nlinarith
  have hr := hz.trans rz
  have ss : s^2 = r^2 - 2 := by rw [rr]; exact Real.sq_sqrt (by linarith)
  have hband : r^2 + 9 ≤ (z+1)^2 := by unfold z; linarith
  have order : (N : ℝ) = r^4 + r^2 + 3 := by
    have : (N : ℝ) = (q : ℝ)^2 + q + 3 := by exact_mod_cast F.order
    rw [show r^4 = (r^2)^2 by ring, rr, this]
  have hn : 25 ≤ q := by exact_mod_cast hq
  have cs := F.core_cs_bound (by omega)
  rw [order, ← rr] at cs
  have hc := core_envelope r F.core.card hr cs
  obtain ⟨hl,hu⟩ := F.traceAEE
  rw [order] at hu
  have margins := band_margins z r s F.core.card _ hr hz rz hband (Real.sqrt_nonneg _) ss
    (Nat.cast_nonneg _) hc hl hu
  have large : 22 < 8*(q : ℝ)^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25) hq 3
    linarith
  apply F.exclude m (r*(8*q^2)) (r*(4*q)) (r*3) (8*q^3) 22 (by norm_num) large
    (uniform_error q r hq rr)
  all_goals
    rw [F.moment_eq, order, rr]
    dsimp only [shift]
    dsimp only [z, s] at margins
    rw [rr] at margins
    linarith only [margins]

end
end Graph
end OddFRS

theorem r_c4_book_frs7_odd_band_le (m q : ℕ) (hm : 2 ≤ m) (hodd : Odd q)
    (hlo : (2 * m + 1)^2 ≤ q) (hhi : q ≤ 4 * m^2 + 8 * m - 5) :
    C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False :=
  fun G => (OddFRS.ofBook (by nlinarith) hodd G).band m hm hlo hhi

theorem r_c4_b43_le_59 : C4BookGraph 59 43 → False :=
  fun G => (OddFRS.ofBook (q := 7) (by decide) (by decide) G).seven

theorem r_c4_b73_le_93 : C4BookGraph 93 73 → False :=
  fun G => (OddFRS.ofBook (q := 9) (by decide) (by decide) G).nine

theorem r_c4_book_frs7_odd_squares_le (m : ℕ) (hm : 1 ≤ m) :
    C4BookGraph (((2 * m + 1)^2)^2 + (2 * m + 1)^2 + 3)
      (((2 * m + 1)^2)^2 - (2 * m + 1)^2 + 1) → False := by
  rcases hm.eq_or_lt with h | h
  · subst m
    exact r_c4_b73_le_93
  apply r_c4_book_frs7_odd_band_le m _ h (Odd.pow (show Odd (2*m+1) from ⟨m,rfl⟩)) le_rfl
  have : (2*m+1)^2 + 5 ≤ 4*m^2 + 8*m := by nlinarith
  omega

theorem r_c4_b601_le_653 : C4BookGraph 653 601 → False :=
  r_c4_book_frs7_odd_squares_le 2 (by decide)

theorem r_c4_b2353_le_2453 : C4BookGraph 2453 2353 → False :=
  r_c4_book_frs7_odd_squares_le 3 (by decide)

namespace OddFRS

open OrthogonalPolarity

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Restore the omitted absolute point. Its neighbors are exactly the
points in the chart at infinity. -/
def full : Option (Point K) → Finset (Option (Point K))
  | none => univ.image fun t : K => some (.inr t)
  | some (.inl p) => (red (.inl p)).image some
  | some (.inr t) => insert none ((red (.inr t)).image some)

theorem some_mem {x y : Point K} : some y ∈ full (some x) ↔ y ∈ red x := by
  cases x <;> simp [full]

theorem full_loopless (x : Option (Point K)) : x ∉ full x := by
  cases x with
  | none => simp [full]
  | some x => exact mt some_mem.mp (loopless x)

theorem full_symmetric {x y : Option (Point K)} : y ∈ full x ↔ x ∈ full y := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · cases y <;> simp [full]
  · cases x <;> simp [full]
  · rw [some_mem, some_mem, OrthogonalPolarity.symm]

theorem full_degree_min (x : Option (Point K)) : Fintype.card K ≤ (full x).card := by
  rcases x with _ | x
  · rw [full, card_image_of_injective, card_univ]
    exact fun _ _ h => Sum.inr.inj (Option.some.inj h)
  have sub : (red x).image some ⊆ full (some x) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact some_mem.mpr hy
  exact (degree x).trans ((card_image_of_injective (red x) (Option.some_injective _)).symm.le.trans
    (card_le_card sub))

theorem at_infinity (x : Point K) :
    (full none ∩ full (some x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨s,_,rfl⟩ := mem_image.mp (show z ∈ univ.image (fun t : K =>
    some (Sum.inr t : Point K)) from (mem_inter.mp hz).1)
  obtain ⟨t,_,rfl⟩ := mem_image.mp (show w ∈ univ.image (fun t : K =>
    some (Sum.inr t : Point K)) from (mem_inter.mp hw).1)
  have a := (mem_erase.mp (some_mem.mp (mem_inter.mp hz).2)).2
  have b := (mem_erase.mp (some_mem.mp (mem_inter.mp hw).2)).2
  rcases x with ⟨i,j⟩ | u
  · exact congrArg (fun t : K => some (Sum.inr t : Point K))
      (((affine_infty i j s).mp a).trans ((affine_infty i j t).mp b).symm)
  exact (infty_infty u s a).elim

theorem full_c4 {x y : Option (Point K)} (h : x ≠ y) : (full x ∩ full y).card ≤ 1 := by
  rcases x with _ | x <;> rcases y with _ | y
  · exact (h rfl).elim
  · exact at_infinity _
  · rw [inter_comm]; exact at_infinity _
  have ne : x ≠ y := fun e => h (congrArg some e)
  have only (hn : none ∈ full (some x) ∩ full (some y)) (z : Point K)
      (hz : some z ∈ full (some x) ∩ full (some y)) : False := by
    simp only [mem_inter, some_mem] at hz
    have mem : z ∈ line x ∩ line y :=
      mem_inter.mpr ⟨(mem_erase.mp hz.1).2, (mem_erase.mp hz.2).2⟩
    rcases x with p | s <;> rcases y with u | t <;> simp [full] at hn
    rw [parallel (fun e => ne (congrArg Sum.inr e))] at mem
    exact notMem_empty _ mem
  apply card_le_one.mpr
  rintro (_ | z) hz (_ | w) hw
  · rfl
  · exact (only hz w hw).elim
  · exact (only hw z hz).elim
  simp only [mem_inter, some_mem] at hz hw
  exact congrArg some (card_le_one.mp (c4 ne) z (mem_inter.mpr hz) w (mem_inter.mpr hw))

theorem lower (K : Type*) [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (size : Fintype.card K = q) (hq : 3 ≤ q) :
    Nonempty (C4BookGraph (q^2 + q + 1) (q^2 - q + 1)) := by
  refine C4BookGraph.of_finset (univ : Finset (Option (Point K))) full ?_
    full_loopless full_symmetric full_c4 ?_
  · simp [Point, Fintype.card_sum, Fintype.card_prod, size, sq]
  intro x _ y _ h _
  have order : q^2 + q + 1 = q^2 - q + 1 + 2*q := by
    have : q ≤ q^2 := by nlinarith only [hq]
    omega
  rw [inter_univ, order]
  have := full_degree_min x
  have := full_degree_min y
  have := full_c4 h
  have := card_union_add_card_inter (full x) (full y)
  omega

end OddFRS

theorem r_c4_book_prime_power_frs7_ge (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a)
    (hq : 3 ≤ p ^ a) :
    Nonempty (C4BookGraph ((p ^ a)^2 + (p ^ a) + 1) ((p ^ a)^2 - (p ^ a) + 1)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p a)
  refine OddFRS.lower (GaloisField p a) ?_ hq
  rw [← Nat.card_eq_fintype_card, GaloisField.card p a (by omega)]

private theorem frs7_window {q : ℕ}
    (lo : Nonempty (C4BookGraph (q^2 + q + 1) (q^2 - q + 1)))
    (hi : C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False) :
    IsExactC4Book (q^2 - q + 1) (q^2 + q + 2) ∨
    IsExactC4Book (q^2 - q + 1) (q^2 + q + 3) := by
  by_cases h : Nonempty (C4BookGraph (q^2 + q + 2) (q^2 - q + 1))
  · exact .inr ⟨h, hi⟩
  exact .inl ⟨lo, fun G => h ⟨G⟩⟩

theorem r_c4_b43_window : IsExactC4Book 43 58 ∨ IsExactC4Book 43 59 :=
  frs7_window (q := 7) (r_c4_book_prime_power_frs7_ge 7 1 (by decide)
    (by decide) (by decide)) r_c4_b43_le_59

theorem r_c4_b73_window : IsExactC4Book 73 92 ∨ IsExactC4Book 73 93 :=
  frs7_window (q := 9) (r_c4_book_prime_power_frs7_ge 3 2 (by decide)
    (by decide) (by decide)) r_c4_b73_le_93

theorem r_c4_book_frs7_odd_prime_squares_window (p a : ℕ) (hp : p.Prime)
    (hodd : Odd p) (ha : 1 ≤ a) :
    let q := p^(2*a)
    IsExactC4Book (q^2 - q + 1) (q^2 + q + 2) ∨
    IsExactC4Book (q^2 - q + 1) (q^2 + q + 3) := by
  obtain ⟨m,hm⟩ : Odd (p^a) := hodd.pow
  have h : p ≤ p^a := Nat.le_self_pow (by omega) _
  have := hp.two_le
  have hq : p^(2*a) = (2*m+1)^2 := by rw [mul_comm, pow_mul, hm]
  apply frs7_window
  · apply r_c4_book_prime_power_frs7_ge p _ hp (by omega)
    rw [hq]
    nlinarith
  rw [hq]
  exact r_c4_book_frs7_odd_squares_le m (by omega)

namespace OddFRS

open scoped Classical in
/-- The first n odd integers are indexed by k < n, with q = 2k + 1. -/
noncomputable def indices (n : ℕ) : Finset ℕ :=
  (range n).filter fun k => ∃ m : ℕ, 2 ≤ m ∧
    (2*m+1)^2 ≤ 2*k+1 ∧ 2*k+1 ≤ 4*m^2 + 8*m - 5

theorem mem_indices {k n : ℕ} : k ∈ indices n ↔ k < n ∧
    ∃ m : ℕ, 2 ≤ m ∧ (2*m+1)^2 ≤ 2*k+1 ∧ 2*k+1 ≤ 4*m^2 + 8*m - 5 := by
  simp [indices]

open scoped Classical in
private theorem mono_indices : Monotone indices :=
  fun _ _ h => filter_subset_filter _ (range_mono h)

private def start (m : ℕ) := 2*m^2 + 2*m

private theorem start_mono : Monotone start := by
  intro i j h
  unfold start
  gcongr

/-- Between consecutive odd squares the band selects 2m-2 of the 4m+4 indices. -/
private theorem block (m : ℕ) (hm : 2 ≤ m) :
    indices (start (m+1)) \ indices (start m) = Ico (start m) (start m + (2*m-2)) := by
  ext k
  rw [mem_sdiff, mem_indices, mem_indices, mem_Ico]
  constructor
  · rintro ⟨⟨hk, i, hi, a, b⟩, hn⟩
    have low : start m ≤ k := le_of_not_gt fun h => hn ⟨h,i,hi,a,b⟩
    have eq : i = m := by
      rcases lt_trichotomy i m with h | h | h
      · have u := start_mono (Nat.succ_le_of_lt h)
        unfold start at u low
        exfalso
        have : 2*k+1+5 ≤ 4*i^2+8*i := by omega
        nlinarith
      · exact h
      · have u := start_mono (Nat.succ_le_of_lt h)
        unfold start at u hk
        exfalso
        nlinarith
    subst i
    exact ⟨low, by unfold start; omega⟩
  rintro ⟨ha,hb⟩
  unfold start at *
  refine ⟨⟨by nlinarith [Nat.sub_le (2*m) 2], m, hm, by nlinarith, ?_⟩, fun h => ?_⟩
  · omega
  · omega

private theorem count_start (m : ℕ) (hm : 2 ≤ m) :
    2 * (indices (start m)).card + 8*m = start m + 4 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e : indices (start 2) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨h,i,hi,a,_⟩ := mem_indices.mp hk
      unfold start at h
      nlinarith
    rw [e]
    decide
  | succ m hm ih =>
    have sub := mono_indices (start_mono (Nat.le_succ m))
    have step := congrArg Finset.card (block m hm)
    rw [card_sdiff_of_subset sub, Nat.card_Ico] at step
    have le := card_le_card sub
    simp only [Nat.succ_eq_add_one] at le step ⊢
    have eq : start (m+1) = start m + 4*m + 4 := by unfold start; ring
    omega

end OddFRS

open Filter Topology OddFRS in
/-- Relative density among odd integers, counted in increasing order. -/
theorem r_c4_book_frs7_odd_band_density :
    Tendsto (fun n : ℕ => ((indices n).card : ℝ) / n) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨u,hu⟩ := exists_nat_gt (3 / ε)
  refine ⟨start (u+2), fun n hn => ?_⟩
  have ex : ∃ j, n < start (j+1) := ⟨n, by unfold start; nlinarith⟩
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
  have r := count_start (m+1) (by omega)
  have a := card_le_card (mono_indices lo)
  have b := card_le_card (mono_indices hi.le)
  rw [show start (m+1) = start m + 4*m + 4 by unfold start; ring] at hi r b
  have ub : 2*((indices n).card : ℝ) ≤ n := by
    exact_mod_cast (show 2*(indices n).card ≤ n by omega)
  have lb : (n : ℝ) ≤ 2*(indices n).card + 12*m := by
    exact_mod_cast (show n ≤ 2*(indices n).card + 12*m by omega)
  have g : 2*(m : ℝ)^2 ≤ n := by
    unfold start at lo
    exact_mod_cast (show 2*m^2 ≤ n by omega)
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) g
  have ue : 3 < m*ε := (div_lt_iff₀ he).mp
    (hu.trans_le (by exact_mod_cast (show u ≤ m by omega)))
  have err : 12*(m : ℝ) < 2*n*ε := by
    linarith only [mul_lt_mul_of_pos_right ue mp, mul_le_mul_of_nonneg_right g he.le]
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ np]
    linarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ np]
  linarith [mul_pos np he]
