import InfiniteC4Books
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Odd parameters in quadrilateral versus book Ramsey numbers

The vertices of degree q form a matching. Counting the pairs missed by
two-step walks determines when adjoining a vertex completes the graph
to a regular one. On completion, folding along the missed pairs amounts
to restricting the adjacency operator to vectors constant on each pair.
The trace gives q ∣ (q + 1)² at the smaller order and q − 1 ∣ (q + 1)²
at the larger order. For q = 5, where the second divisibility holds,
two matchings on each neighborhood force a quadrilateral.
-/

open Finset

namespace OddBooks

variable {V : Type} [Fintype V] [DecidableEq V] {q N n : ℕ}

def missed (R : V → Finset V) (x : V) :=
  univ.filter fun y => y ≠ x ∧ (R y ∩ R x).card = 0

theorem mem_missed {R : V → Finset V} {x y : V} :
    y ∈ missed R x ↔ y ≠ x ∧ (R y ∩ R x).card = 0 := by simp [missed]

theorem miss_symm {R : V → Finset V} {x y : V} :
    y ∈ missed R x ↔ x ∈ missed R y := by
  rw [mem_missed, mem_missed, inter_comm, ne_comm]

/-- Count a set of endpoints, separating returns and missed endpoints. -/
theorem endpoints (R : V → Finset V)
    (c4 : ∀ {x y}, x ≠ y → (R x ∩ R y).card ≤ 1) (x : V) (S : Finset V) :
    (∑ z ∈ S, (R z ∩ R x).card) + (S ∩ missed R x).card + (if x ∈ S then 1 else 0) =
      S.card + (if x ∈ S then (R x).card else 0) := by
  have h := sum_congr (s₁ := S) (s₂ := S) rfl (f := fun z =>
      (R z ∩ R x).card + (if z ∈ missed R x then 1 else 0) + (if x = z then 1 else 0))
    (g := fun z => 1 + (if x = z then (R x).card else 0)) fun z _ => by
      by_cases e : z = x
      · subst z
        simp [mem_missed, Nat.add_comm]
      have := c4 e
      simp only [mem_missed, ne_eq, e, not_false_eq_true, true_and, Ne.symm e, if_false]
      split <;> omega
  simpa only [sum_add_distrib, sum_boole, filter_mem_eq_inter, Nat.cast_id, sum_ite_eq,
    sum_const, nsmul_eq_mul, mul_one, filter_eq, apply_ite card, card_singleton, card_empty] using h

/-- At even degree a single missed vertex must lie outside the neighborhood. -/
theorem no_missed_edge (R : V → Finset V)
    (irr : ∀ x, x ∉ R x) (c4 : ∀ {x y}, x ≠ y → (R x ∩ R y).card ≤ 1)
    (x : V) (ev : Even (R x).card)
    (es : Even (∑ z ∈ R x, (R z ∩ R x).card)) (hm : (missed R x).card ≤ 1)
    {z : V} (hz : z ∈ R x) (h : z ∈ missed R x) : False := by
  have bound := (card_le_card (inter_subset_right (s₁ := R x))).trans hm
  have pos := card_pos.mpr (show (R x ∩ missed R x).Nonempty from ⟨z, mem_inter.mpr ⟨hz,h⟩⟩)
  have he := endpoints R c4 x (R x)
  simp only [irr, if_false] at he
  obtain ⟨a, ha⟩ := ev
  obtain ⟨b, hb⟩ := es
  omega

section Low

variable (G : C4BookGraph N n) (gap : N = n + 2 * q + 1)
    (order : N ≤ q * (q + 1) + 1) (hq : 4 ≤ q) (odd : Odd q)
include gap order hq

theorem count_missed (x : Fin N) :
    (missed G.red x).card + (G.red x).card * q + 1 = N + G.lowDegree q x := by
  have e := endpoints G.red G.c4 x univ
  rw [← G.exchange] at e
  simp only [inter_univ, univ_inter, mem_univ, if_true, card_univ, Fintype.card_fin] at e
  have d : ∑ z ∈ G.red x, ((G.red z).card + if z ∈ G.low q then 1 else 0) =
      (G.red x).card * (q + 1) := by
    apply sum_const_nat
    intro z _
    split
    · rename_i h
      rw [G.mem_low.mp h]
    · rename_i h
      rw [G.degree_high gap order hq h, add_zero]
  rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, Nat.cast_id, Nat.mul_succ] at d
  unfold C4BookGraph.lowDegree
  omega

theorem high_misses {x} (hx : x ∉ G.low q) :
    (missed G.red x).card + q * (q + 1) + 1 = N + G.lowDegree q x := by
  have h := count_missed G gap order hq x
  rwa [G.degree_high gap order hq hx, Nat.mul_comm] at h

include odd

/-- A low vertex has an unmatched neighbor. If that neighbor were high,
it could have only one low neighbor, contradicting parity at even degree. -/
theorem partner {x} (hx : x ∈ G.low q) :
    ∃ w ∈ G.red x, w ∈ G.low q ∧ w ∈ missed G.red x := by
  have pos : 0 < (G.red x ∩ missed G.red x).card := by
    have e := endpoints G.red G.c4 x (G.red x)
    simp only [G.loopless, if_false, G.mem_low.mp hx] at e
    obtain ⟨a, ha⟩ := G.even_sum (G.red x)
    obtain ⟨b, hb⟩ := odd
    omega
  obtain ⟨w, hw⟩ := card_pos.mp pos
  obtain ⟨ew, mw⟩ := mem_inter.mp hw
  refine ⟨w, ew, ?_, mw⟩
  by_contra wh
  have ld : G.lowDegree q w ≤ 1 := by
    apply le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
    intro z hz
    obtain ⟨ez, lz⟩ := mem_inter.mp hz
    apply mem_singleton.mpr
    by_contra ne
    have a := G.low_adjacent gap hx lz (Ne.symm ne) ew (G.symm.mp ez)
    exact (Nat.ne_of_gt (card_pos.mpr ⟨z, mem_inter.mpr ⟨ez, a⟩⟩))
      (mem_missed.mp mw).2
  have m := high_misses G gap order hq wh
  apply no_missed_edge G.red G.loopless G.c4 w _ (G.even_sum _) (by omega)
    (G.symm.mp ew) (miss_symm.mp mw)
  rw [G.degree_high gap order hq wh]
  exact odd.add_one

theorem unique_low (v : Fin N) : G.lowDegree q v ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨ex, lx⟩ := mem_inter.mp hx
  obtain ⟨ey, ly⟩ := mem_inter.mp hy
  by_contra ne
  obtain ⟨w, ew, lw, mw⟩ := partner G gap order hq odd lx
  have a := G.low_adjacent gap lx ly ne (G.symm.mp ex) (G.symm.mp ey)
  have eq : w = y := by
    by_contra wy
    have e := G.low_adjacent gap lw ly wy (G.symm.mp ew) (G.symm.mp a)
    exact (Nat.ne_of_gt (card_pos.mpr ⟨y, mem_inter.mpr ⟨e, a⟩⟩)) (mem_missed.mp mw).2
  subst y
  exact (Nat.ne_of_gt (card_pos.mpr ⟨v, mem_inter.mpr ⟨G.symm.mp ey, G.symm.mp ex⟩⟩))
    (mem_missed.mp mw).2

theorem low_miss_low {x y} (lx : x ∈ G.low q) (ly : y ∈ G.low q) (ne : y ≠ x) :
    y ∈ missed G.red x := by
  refine mem_missed.mpr ⟨ne, ?_⟩
  by_contra h
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨ey,ex⟩ := mem_inter.mp hz
  exact ne (card_le_one.mp (unique_low G gap order hq odd z) y
    (mem_inter.mpr ⟨G.symm.mp ey, ly⟩) x (mem_inter.mpr ⟨G.symm.mp ex, lx⟩))

theorem low_one {x} (hx : x ∈ G.low q) : G.lowDegree q x = 1 := by
  obtain ⟨w, ew, lw, _⟩ := partner G gap order hq odd hx
  exact le_antisymm (unique_low G gap order hq odd x) (card_pos.mpr ⟨w, mem_inter.mpr ⟨ew,lw⟩⟩)

theorem low_bound : (G.low q).card * q ≤ N := by
  rw [← G.incidences]
  have h := sum_le_sum (s := univ) (g := fun _ => 1)
    fun x _ => unique_low G gap order hq odd x
  simpa using h

theorem sub1_size (size : N = q * (q + 1)) : (G.low q).card = q + 1 := by
  have one (x : Fin N) (_ : x ∈ univ) : G.lowDegree q x = 1 := by
    by_cases h : x ∈ G.low q
    · exact low_one G gap order hq odd h
    have := high_misses G gap order hq h
    have := unique_low G gap order hq odd x
    omega
  have e := G.incidences (q := q)
  rw [sum_const_nat one, card_univ, Fintype.card_fin, mul_one] at e
  rw [Nat.mul_comm q] at size
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (e.symm.trans size)

variable (size : N = q * (q + 1) + 1)
include size

/-- If all missed pairs meet the low set, the incidence count forces
exactly three low vertices, impossible for a matching. -/
theorem missed_high_pair (pos : 0 < (G.low q).card) :
    ∃ y ∉ G.low q, ∃ z ∉ G.low q, z ∈ missed G.red y := by
  by_contra! h
  let L := G.low q
  have total : ∑ y, (missed G.red y ∩ L).card = ∑ x ∈ L, (missed G.red x).card := by
    have count (y) (S : Finset (Fin N)) :
        (missed G.red y ∩ S).card = ∑ x ∈ S, if x ∈ missed G.red y then 1 else 0 := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
    conv_lhs => simp only [count]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [← inter_univ (missed G.red x), count]
    exact sum_congr rfl fun y _ => if_congr miss_symm rfl rfl
  have lows (x) (hx : x ∈ L) : (missed G.red x).card = q + 1 := by
    have hc := count_missed G gap order hq x
    rw [G.mem_low.mp hx, low_one G gap order hq odd hx] at hc
    rw [Nat.mul_succ] at size
    omega
  have cross (x) (_ : x ∈ univ) : (missed G.red x ∩ L).card + 2 * (if x ∈ L then 1 else 0) =
      G.lowDegree q x + (if x ∈ L then L.card else 0) := by
    by_cases hx : x ∈ L
    · have eq : missed G.red x ∩ L = L.erase x := by
        ext y
        exact ⟨fun hy => mem_erase.mpr ⟨(mem_missed.mp (mem_inter.mp hy).1).1,
          (mem_inter.mp hy).2⟩, fun hy => mem_inter.mpr
            ⟨low_miss_low G gap order hq odd hx (mem_erase.mp hy).2 (mem_erase.mp hy).1,
              (mem_erase.mp hy).2⟩⟩
      rw [eq, card_erase_of_mem hx, if_pos hx, if_pos hx, low_one G gap order hq odd hx]
      have := card_pos.mpr ⟨x,hx⟩
      omega
    · have sub : missed G.red x ⊆ L := by
        intro z hz
        by_contra hz'
        exact h x hx z hz' hz
      rw [inter_eq_left.mpr sub, if_neg hx, if_neg hx]
      have := high_misses G gap order hq hx
      omega
  have e := sum_congr rfl cross
  simp only [sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter,
    Nat.cast_id, ← sum_filter, sum_const, nsmul_eq_mul, total, sum_const_nat lows,
    G.incidences] at e
  obtain ⟨k, hk⟩ := G.even_sum L
  change ∑ y ∈ G.low q, G.lowDegree q y = k + k at hk
  rw [sum_const_nat (fun x hx => low_one G gap order hq odd hx), mul_one] at hk
  change L.card = k + k at hk
  change 0 < L.card at pos
  change L.card * (q + 1) + 2 * L.card = L.card * q + L.card * L.card at e
  have eq : L.card * 3 = L.card * L.card := by nlinarith only [e]
  have := Nat.eq_of_mul_eq_mul_left pos eq
  omega

/-- Comparing the two ways of counting three-step walks from y to o
excludes neighbors o of z without a low neighbor. -/
theorem full_neighborhood {y z} (hy : y ∉ G.low q)
    (miss : z ∈ missed G.red y) {o} (ho : o ∈ G.red z) : G.lowDegree q o = 1 := by
  by_cases lo : o ∈ G.low q
  · exact low_one G gap order hq odd lo
  have hm := high_misses G gap order hq lo
  have b := unique_low G gap order hq odd o
  by_contra bad
  have empty : missed G.red o = ∅ := card_eq_zero.mp (by omega)
  have f := endpoints G.red G.c4 y (G.red o)
  have g := endpoints G.red G.c4 o (G.red y)
  have p := card_pos.mpr (show (G.red o ∩ missed G.red y).Nonempty from
    ⟨z, mem_inter.mpr ⟨G.symm.mp ho, miss⟩⟩)
  rw [G.exchange, G.degree_high gap order hq lo, G.degree_high gap order hq hy,
    if_congr (G.symm (x := o) (y := y)) rfl rfl,
    if_congr (G.symm (x := o) (y := y)) rfl rfl] at f
  rw [empty, inter_empty, card_empty, G.degree_high gap order hq lo,
    G.degree_high gap order hq hy] at g
  omega

theorem sub0_size (pos : 0 < (G.low q).card) : (G.low q).card = q + 1 := by
  obtain ⟨y,hy,z,hz,miss⟩ := missed_high_pair G gap order hq odd size pos
  have eq : ∑ o ∈ G.red z, G.lowDegree q o = (G.red z).card * 1 :=
    sum_const_nat fun o ho => full_neighborhood G gap order hq odd size hy miss ho
  unfold C4BookGraph.lowDegree at eq
  rw [G.exchange, G.degree_high gap order hq hz, mul_one] at eq
  have c := sum_le_sum (s := G.low q) (g := fun _ => 1)
    fun x hx => G.c4 (show x ≠ z by rintro rfl; contradiction)
  rw [eq, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at c
  refine le_antisymm ?_ c
  by_contra! h
  have d := Nat.mul_le_mul_right q h
  rw [Nat.succ_mul, Nat.mul_comm (q + 1)] at d
  have := low_bound G gap order hq odd
  omega

end Low

/-- A regular completion of the red graph. -/
structure Regular (V : Type) [DecidableEq V] (q : ℕ) where
  red : V → Finset V
  loopless : ∀ x, x ∉ red x
  symm : ∀ {x y}, y ∈ red x ↔ x ∈ red y
  c4 : ∀ {x y}, x ≠ y → (red x ∩ red y).card ≤ 1
  degree : ∀ x, (red x).card = q + 1

/-- Adjoin a vertex whose neighborhood consists precisely of the lows. -/
def complete (G : C4BookGraph N n) (gap : N = n + 2 * q + 1)
    (order : N ≤ q * (q + 1) + 1) (hq : 4 ≤ q) (odd : Odd q)
    (size : (G.low q).card = q + 1) : Regular (Option (Fin N)) q := by
  let lift (S : Finset (Fin N)) := S.map Function.Embedding.some
  let R : Option (Fin N) → Finset (Option (Fin N))
    | none => lift (G.low q)
    | some x => if x ∈ G.low q then insert none (lift (G.red x)) else lift (G.red x)
  have no (S) : none ∉ lift S := by simp [lift, Function.Embedding.some]
  have yes (S) (x : Fin N) : some x ∈ lift S ↔ x ∈ S := by
    simp [lift, Function.Embedding.some]
  have adj (x y) : some y ∈ R (some x) ↔ y ∈ G.red x := by
    simp only [R]; split <;> simp [yes]
  have apex (x) : none ∈ R (some x) ↔ x ∈ G.low q := by
    simp only [R]; split <;> rename_i h <;> simp [h, no]
  have inter (S T : Finset (Fin N)) :
      (lift S ∩ lift T).card = (S ∩ T).card := by rw [← map_inter, card_map]
  have drop (S T : Finset (Fin N)) :
      lift S ∩ insert none (lift T) = lift S ∩ lift T := by
    ext z
    by_cases h : z = none
    · subst z; simp [no]
    simp [h]
  have cap (x) : (R none ∩ R (some x)).card ≤ 1 := by
    have := unique_low G gap order hq odd x
    unfold C4BookGraph.lowDegree at this
    simp only [R]
    split <;> simp only [drop, inter, inter_comm (G.low q), this]
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rintro (_|x)
    · exact no _
    · exact mt (adj x x).mp (G.loopless x)
  · rintro (_|x) (_|y)
    · rfl
    · exact (yes _ y).trans (apex y).symm
    · exact (apex x).trans (yes _ x).symm
    · rw [adj, adj, G.symm]
  · rintro (_|x) (_|y) ne
    · contradiction
    · exact cap y
    · rw [inter_comm]; exact cap x
    have h : x ≠ y := fun e => ne (congrArg some e)
    simp only [R]
    split <;> rename_i hx <;> split <;> rename_i hy
    · rw [← insert_inter_distrib, card_insert_of_notMem (by simp [no]), inter,
        (mem_missed.mp (low_miss_low G gap order hq odd hy hx h)).2]
    · rw [inter_comm, drop, inter]; exact G.c4 h.symm
    · rw [drop, inter]; exact G.c4 h
    · rw [inter]; exact G.c4 h
  · rintro (_|x)
    · simpa only [R, lift, card_map] using size
    simp only [R]
    split <;> rename_i h
    · rw [card_insert_of_notMem (no _), card_map, G.mem_low.mp h]
    · rw [card_map, G.degree_high gap order hq h]

namespace Regular

variable (B : Regular V q)

theorem miss_count {t : ℕ} (size : Fintype.card V = q * (q + 1) + 1 + t) (x : V) :
    (missed B.red x).card = t := by
  have e := endpoints B.red B.c4 x univ
  have count (z) : (B.red z ∩ B.red x).card =
      ∑ y ∈ B.red x, if z ∈ B.red y then 1 else 0 := by
    simp only [B.symm (y := z), sum_boole, filter_mem_eq_inter, Nat.cast_id, inter_comm]
  simp only [count, univ_inter, mem_univ, if_true, card_univ, B.degree] at e
  rw [sum_comm] at e
  simp only [sum_boole, filter_mem_eq_inter, Nat.cast_id, univ_inter, B.degree, sum_const,
    nsmul_eq_mul] at e
  rw [Nat.add_mul, one_mul] at e
  omega

theorem triangles (x : V) : Even (∑ z ∈ B.red x, (B.red z ∩ B.red x).card) := by
  let i := Fintype.equivFin V
  let f (z y : V) : ℕ := if y ∈ B.red z ∧ i z < i y then 1 else 0
  refine ⟨∑ z ∈ B.red x, ∑ y ∈ B.red x, f z y, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_add_distrib, inter_comm, ← filter_mem_eq_inter,
    ← Nat.cast_id ((B.red x).filter fun y => y ∈ B.red z).card, ← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  unfold f
  rcases lt_trichotomy (i z) (i y) with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · obtain rfl := i.injective h
    simp [B.loopless]
  · simp [h, not_lt_of_ge h.le, B.symm (x := y) (y := z)]

/-- The involution pairs the missed vertices. At the smaller order it is
the identity, so the same matrix argument works at both orders. -/
theorem matching {t : ℕ} (size : Fintype.card V = q * (q + 1) + 1 + t)
    (ht : t ≤ 1) (odd : Odd q) :
    ∃ m : V → V, Function.Involutive m ∧ (∀ x, m x ∉ B.red x) ∧
      (∀ x, m x = x ↔ t = 0) ∧
      ∀ x y, y ≠ x → ((B.red y ∩ B.red x).card = 0 ↔ y = m x) := by
  have mc := B.miss_count size
  by_cases h : t = 0
  · subst t
    refine ⟨id, fun _ => rfl, B.loopless, fun _ => by simp, ?_⟩
    intro x y ne
    refine ⟨fun a => ?_, fun e => absurd e ne⟩
    have : y ∈ missed B.red x := mem_missed.mpr ⟨ne,a⟩
    rw [card_eq_zero.mp (mc x)] at this
    contradiction
  have one (x : V) : ∃ y, missed B.red x = {y} := card_eq_one.mp ((mc x).trans (by omega))
  choose m hm using one
  have eq (x y) : y ∈ missed B.red x ↔ y = m x := by rw [hm, mem_singleton]
  have mem (x) := (eq x (m x)).mpr rfl
  refine ⟨m, fun x => ((eq (m x) x).mp (miss_symm.mp (mem x))).symm, ?_, ?_, ?_⟩
  · intro x hx
    exact no_missed_edge B.red B.loopless B.c4 x (by rw [B.degree]; exact odd.add_one)
      (B.triangles x) ((mc x).le.trans ht) hx (mem x)
  · intro x
    simp [(mem_missed.mp (mem x)).1, h]
  · intro x y ne
    rw [← eq, mem_missed, and_iff_right ne]

open Matrix

private theorem trace_projection (P : Matrix V V ℝ) (hp : P * P = P) :
    ∃ a : ℕ, P.trace = a := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  exact ⟨_, P.trace_toLin'_eq.symm.trans (LinearMap.IsIdempotentElem.isProj_range _ h).trace⟩

/-- On the range of P the two eigenvalues are ±√k. The trace of the
positive spectral projection is integral, so k divides the squared trace. -/
private theorem trace_dvd (A P : Matrix V V ℝ) (k d : ℕ) (hk : 0 < k)
    (hp : P * P = P) (comm : P * A = A * P) (act : A * A * P = (k : ℝ) • P)
    (ht : (A * P).trace = -(d : ℝ)) : k ∣ d^2 := by
  let s := Real.sqrt (k : ℝ)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  have ss : s * s = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  let X := s⁻¹ • (A * P)
  have xp : X * P = X := by
    unfold X
    rw [Matrix.smul_mul, mul_assoc, hp]
  have px : P * X = X := by
    unfold X
    rw [Matrix.mul_smul, ← mul_assoc, comm, mul_assoc, hp]
  have xx : X * X = P := by
    unfold X
    rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc (A * P), mul_assoc A P A,
      comm, ← mul_assoc A A, act, Matrix.smul_mul, hp, smul_smul, smul_smul,
      ← ss, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hs hs), one_smul]
  have proj : ((1/2 : ℝ) • (P + X)) * ((1/2 : ℝ) • (P + X)) =
      (1/2 : ℝ) • (P + X) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, hp, px, xp, xx]
    module
  obtain ⟨a, ha⟩ := trace_projection P hp
  obtain ⟨b, hb⟩ := trace_projection _ proj
  unfold X at hb
  rw [trace_smul, trace_add, ha, smul_eq_mul, trace_smul, ht, smul_eq_mul] at hb
  have rel : (d : ℝ) = s * (a - 2 * (b : ℝ)) := by
    field_simp at hb
    linarith
  apply Int.natCast_dvd_natCast.mp
  refine ⟨((a : ℤ) - 2 * b)^2, ?_⟩
  have e : (d : ℝ)^2 = k * (a - 2 * (b : ℝ))^2 := by rw [rel, mul_pow, sq s, ss]
  exact_mod_cast e

/-- Fold the matching by projecting onto its invariant subspace, then
remove the constant vector. There the square is k and the trace is −d. -/
private theorem folded_trace (k d : ℕ) (hk : 0 < k) (hv : 0 < Fintype.card V)
    (A M J : Matrix V V ℝ)
    (aa : A * A = ((k : ℝ) + 1) • (1 : Matrix V V ℝ) + J - M)
    (mm : M * M = 1) (mj : M * J = J) (jm : J * M = J)
    (jj : J * J = (Fintype.card V : ℝ) • J)
    (aj : A * J = (d : ℝ) • J) (ja : J * A = (d : ℝ) • J)
    (ta : A.trace = 0) (tj : J.trace = Fintype.card V) (tam : (A * M).trace = 0) :
    k ∣ d^2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have ma : M * A = A * M := by
    have h : (A * A) * A = A * (A * A) := mul_assoc _ _ _
    rw [aa, sub_mul, add_mul, Matrix.smul_mul, one_mul, ja,
      mul_sub, mul_add, Matrix.mul_smul, mul_one, aj] at h
    exact sub_right_inj.mp h
  let P := (1/2 : ℝ) • (1 + M) - (Fintype.card V : ℝ)⁻¹ • J
  have mp : M * P = P := by
    unfold P
    rw [mul_sub, Matrix.mul_smul, mul_add, mul_one, mm, Matrix.mul_smul, mj, add_comm M]
  have jp : J * P = 0 := by
    unfold P
    rw [mul_sub, Matrix.mul_smul, mul_add, mul_one, jm, Matrix.mul_smul, jj,
      smul_smul, inv_mul_cancel₀ hn, one_smul]
    module
  apply trace_dvd A P k d hk
  · change ((1/2 : ℝ) • (1 + M) - (Fintype.card V : ℝ)⁻¹ • J) * P = P
    rw [sub_mul, Matrix.smul_mul, add_mul, one_mul, mp, Matrix.smul_mul, jp]
    module
  · unfold P
    rw [sub_mul, Matrix.smul_mul, add_mul, one_mul, ma, Matrix.smul_mul, ja,
      mul_sub, Matrix.mul_smul, mul_add, mul_one, Matrix.mul_smul, aj]
  · rw [aa, sub_mul, add_mul, Matrix.smul_mul, one_mul, jp, mp]
    module
  · unfold P
    rw [mul_sub, Matrix.mul_smul, mul_add, mul_one, Matrix.mul_smul, aj, trace_sub,
      trace_smul, trace_add, ta, tam, trace_smul, trace_smul, tj, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_left_comm (Fintype.card V : ℝ)⁻¹, inv_mul_cancel₀ hn]
    ring

include B in
theorem obstruction {t : ℕ} (size : Fintype.card V = q * (q + 1) + 1 + t)
    (ht : t ≤ 1) (odd : Odd q) (large : (t + 1)^2 < q - t) : False := by
  obtain ⟨m, inv, edge, fixed, miss⟩ := B.matching size ht odd
  let A : Matrix V V ℝ := Matrix.of fun x y => if y ∈ B.red x then 1 else 0
  let M : Matrix V V ℝ := Matrix.of fun x y => if m x = y then 1 else 0
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  have mulM (D : Matrix V V ℝ) (x y) : (D * M) x y = D x (m y) := by
    simp only [Matrix.mul_apply, M, of_apply, inv.eq_iff, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  have mulA (D : Matrix V V ℝ) (x y) :
      (D * A) x y = ∑ z ∈ B.red y, D x z := by
    simp only [Matrix.mul_apply, A, of_apply, B.symm (y := y), mul_ite, mul_one, mul_zero,
      ← sum_filter, filter_mem_eq_inter, univ_inter]
  have dvd : q - t ∣ (q + 1)^2 := by
    apply folded_trace (q - t) (q + 1) (by omega) (by omega) A M J
    · ext x y
      rw [mulA]
      simp only [A, of_apply, sum_boole, filter_mem_eq_inter, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J, M]
      by_cases h : x = y
      · subst y
        rw [inter_self, B.degree, if_pos rfl]
        rcases Nat.eq_zero_or_pos t with e|e
        · simp [e, fixed]
        have e1 : t = 1 := by omega
        rw [if_neg (mt (fixed x).mp e.ne'), Nat.cast_sub (by omega), e1]
        push_cast
        ring
      replace h : x ≠ y := h
      rw [if_neg h]
      by_cases he : m x = y
      · rw [if_pos he, (miss x y h.symm).mpr he.symm]
        simp
      have one : (B.red y ∩ B.red x).card = 1 :=
        le_antisymm (B.c4 h.symm) (Nat.pos_of_ne_zero (mt (miss x y h.symm).mp (Ne.symm he)))
      simp [one, he]
    · ext x y
      rw [mulM]
      simp [M, inv.injective.eq_iff, Matrix.one_apply]
    · ext x y
      simp [Matrix.mul_apply, M, J]
    · ext x y
      rw [mulM]
      rfl
    · ext x y
      simp [Matrix.mul_apply, J]
    · ext x y
      simp [Matrix.mul_apply, A, J, B.degree]
    · ext x y
      rw [mulA]
      simp [J, B.degree]
    · simp [Matrix.trace, A, B.loopless]
    · simp [Matrix.trace, J]
    · simp [Matrix.trace, mulM, A, edge]
  have eq : (q + 1)^2 = (q - t) * (q + t + 2) + (t + 1)^2 := by
    have e : q - t + t = q := Nat.sub_add_cancel (by omega)
    linear_combination (q + t + 2) * e.symm
  rw [eq, ← Nat.dvd_add_iff_right (dvd_mul_right _ _)] at dvd
  exact (not_le_of_gt large) (Nat.le_of_dvd (by positivity) dvd)

end Regular

theorem sub0 (q : ℕ) (odd : Odd q) (hq : 5 ≤ q)
    (exclude : Regular (Option (Fin (q^2 + q + 1))) q → False)
    (G : C4BookGraph (q^2 + q + 1) (q^2 - q)) : False := by
  have size : q^2 + q + 1 = q * (q + 1) + 1 := by ring
  have := Nat.le_self_pow (by decide : 2 ≠ 0) q
  have gap : q^2 + q + 1 = q^2 - q + 2 * q + 1 := by omega
  by_cases h : 0 < (G.low q).card
  · exact exclude (complete G gap size.le (by omega) odd
      (sub0_size G gap size.le (by omega) odd size h))
  have all (x) : x ∉ G.low q := fun hx => h (card_pos.mpr ⟨x,hx⟩)
  let B : Regular (Fin (q^2 + q + 1)) q :=
    ⟨G.red, G.loopless, G.symm, G.c4, fun x => G.degree_high gap size.le (by omega) (all x)⟩
  exact B.obstruction (t := 0) (by rw [Fintype.card_fin]; exact size) (by decide) odd (by omega)

end OddBooks

open OddBooks

theorem r_c4_book_odd_sub1_le (q : ℕ) (odd : Odd q) (hq : 5 ≤ q)
    (G : C4BookGraph (q^2 + q) (q^2 - q - 1)) : False := by
  have size : q^2 + q = q * (q + 1) := by ring
  have := Nat.mul_le_mul_left q hq
  rw [← sq] at this
  have gap : q^2 + q = q^2 - q - 1 + 2 * q + 1 := by omega
  have order : q^2 + q ≤ q * (q + 1) + 1 := by omega
  let B := complete G gap order (by omega) odd (sub1_size G gap order (by omega) odd size)
  exact B.obstruction (t := 0) (by rw [Fintype.card_option, Fintype.card_fin, size])
    (by decide) odd (by omega)

theorem r_c4_book_sub1_le (q : ℕ) (hq : 4 ≤ q) :
    C4BookGraph (q^2 + q) (q^2 - q - 1) → False := by
  rcases Nat.even_or_odd q with even|odd
  · exact r_c4_book_even_sub1_le q even hq
  · apply r_c4_book_odd_sub1_le q odd
    obtain ⟨k,hk⟩ := odd
    omega

theorem r_c4_book_odd_sub0_le (q : ℕ) (odd : Odd q) (hq : 7 ≤ q) :
    C4BookGraph (q^2 + q + 1) (q^2 - q) → False := by
  apply OddBooks.sub0 q odd (by omega)
  intro B
  exact B.obstruction (t := 1) (by rw [Fintype.card_option, Fintype.card_fin]; ring)
    (by decide) odd (by norm_num; omega)

namespace OddBooks

variable {V : Type} [DecidableEq V] {S : Finset V} {R T : V → V → Prop}

/-- One of the two matchings on the six neighbors of a vertex. -/
structure Pairing (S : Finset V) (R : V → V → Prop) : Prop where
  irr : ∀ x, ¬ R x x
  sym : ∀ {x y}, R x y → R y x
  partner : ∀ x ∈ S, ∃ y ∈ S, R x y
  unique : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → R x y → R x z → y = z

namespace Pairing

variable (P : Pairing S R) (Q : Pairing S T)
    (disj : ∀ {x y}, R x y → T x y → False) (size : S.card = 6)

include P size in
theorem last_pair {a b c d e f : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (ab : R a b) (cd : R c d) (ac : a ≠ c) (ad : a ≠ d)
    (out : e ∉ ({a,b,c,d} : Finset V)) (out' : f ∉ ({a,b,c,d} : Finset V))
    (ne : e ≠ f) : R e f := by
  have ab' : a ≠ b := by rintro rfl; exact P.irr _ ab
  have cd' : c ≠ d := by rintro rfl; exact P.irr _ cd
  have bc : b ≠ c := by
    rintro rfl
    exact ad (P.unique hb ha hd (P.sym ab) cd)
  have bd : b ≠ d := by
    rintro rfl
    exact ac (P.unique hb ha hc (P.sym ab) (P.sym cd))
  have sub : ({e,a,b,c,d} : Finset V) ⊆ S := by
    simp [insert_subset_iff, he, ha, hb, hc, hd]
  have n : ({e,a,b,c,d} : Finset V).card = 5 := by
    rw [card_insert_of_notMem out, card_insert_of_notMem (by simp [ab', ac, ad]),
      card_insert_of_notMem (by simp [bc, bd]), card_pair cd']
  have le : (S \ {e,a,b,c,d}).card ≤ 1 := by rw [card_sdiff_of_subset sub, size, n]
  obtain ⟨z,hz,ez⟩ := P.partner e he
  have zo : z ∉ ({e,a,b,c,d} : Finset V) := by
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact P.irr _ ez
    · exact out (by simp [P.unique hz he hb (P.sym ez) ab])
    · exact out (by simp [P.unique hz he ha (P.sym ez) (P.sym ab)])
    · exact out (by simp [P.unique hz he hd (P.sym ez) cd])
    · exact out (by simp [P.unique hz he hc (P.sym ez) (P.sym cd)])
  have eq := card_le_one.mp le z (mem_sdiff.mpr ⟨hz,zo⟩) f
    (mem_sdiff.mpr ⟨hf, by rw [mem_insert]; exact not_or.mpr ⟨ne.symm,out'⟩⟩)
  exact eq ▸ ez

include P Q disj size in
/-- Two disjoint perfect matchings on six points give a single alternating cycle. -/
theorem cycle {a : V} (ha : a ∈ S) :
    ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S, ∃ f ∈ S,
      R a b ∧ T b c ∧ R c d ∧ T d e ∧ R e f ∧ T f a ∧
      a ≠ d ∧ b ≠ e ∧ b ≠ d ∧ a ≠ e ∧ c ≠ e ∧ f ≠ d := by
  obtain ⟨b,hb,ab⟩ := P.partner a ha
  obtain ⟨c,hc,bc⟩ := Q.partner b hb
  obtain ⟨f,hf,af⟩ := Q.partner a ha
  have ab' : a ≠ b := by rintro rfl; exact P.irr _ ab
  have bc' : b ≠ c := by rintro rfl; exact Q.irr _ bc
  have af' : a ≠ f := by rintro rfl; exact Q.irr _ af
  have ac : a ≠ c := by rintro rfl; exact disj ab (Q.sym bc)
  have bf : b ≠ f := by rintro rfl; exact disj ab af
  have cf : c ≠ f := by
    rintro rfl
    exact ab' (Q.unique hc ha hb (Q.sym af) (Q.sym bc))
  have sub : ({a,b,c,f} : Finset V) ⊆ S := by simp [insert_subset_iff,ha,hb,hc,hf]
  have cnt : (S \ {a,b,c,f}).card = 2 := by
    rw [card_sdiff_of_subset sub, size, card_insert_of_notMem (by simp [ab',ac,af']),
      card_insert_of_notMem (by simp [bc',bf]), card_pair cf]
  obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp cnt
  have hx := mem_sdiff.mp (show x ∈ S \ {a,b,c,f} by simp [eq])
  have hy := mem_sdiff.mp (show y ∈ S \ {a,b,c,f} by simp [eq])
  have link := Q.last_pair size ha hf hb hc hx.1 hy.1 af bc ab' ac
    (by simpa only [mem_insert, mem_singleton, or_left_comm, or_comm, or_assoc] using hx.2)
    (by simpa only [mem_insert, mem_singleton, or_left_comm, or_comm, or_assoc] using hy.2) xy
  have ncf : ¬ R c f := fun h =>
    disj (P.last_pair size ha hb hc hf hx.1 hy.1 ab h ac af' hx.2 hy.2 xy) link
  obtain ⟨d,hd,cd⟩ := P.partner c hc
  have out : d ∈ S \ {a,b,c,f} := by
    refine mem_sdiff.mpr ⟨hd, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact bc' (P.unique hd hb hc ab (P.sym cd))
    · exact ac (P.unique hd ha hc (P.sym ab) (P.sym cd))
    · exact P.irr _ cd
    · exact ncf cd
  have other : ∃ e ∈ S \ {a,b,c,f}, d ≠ e ∧ T d e := by
    rw [eq, mem_insert, mem_singleton] at out
    rcases out with rfl|rfl
    · exact ⟨y,mem_sdiff.mpr hy,xy,link⟩
    · exact ⟨x,mem_sdiff.mpr hx,xy.symm,Q.sym link⟩
  obtain ⟨e,he,de,te⟩ := other
  have ho := (mem_sdiff.mp out).2
  obtain ⟨he,eo⟩ := mem_sdiff.mp he
  simp only [mem_insert, mem_singleton, not_or] at ho eo
  have ef := P.last_pair size ha hb hc hd he hf ab cd ac (Ne.symm ho.1)
    (by simp [eo.1,eo.2.1,eo.2.2.1, de.symm])
    (by simp [af'.symm,bf.symm,cf.symm,Ne.symm ho.2.2.2]) eo.2.2.2
  exact ⟨b,hb,c,hc,d,hd,e,he,f,hf,ab,bc,cd,te,ef,Q.sym af,Ne.symm ho.1,Ne.symm eo.2.1,
    Ne.symm ho.2.1,Ne.symm eo.1,Ne.symm eo.2.2.1,Ne.symm ho.2.2.2⟩

end Pairing

/-- The two vertices in a fiber have disjoint neighborhoods. -/
structure Cover (V : Type) [DecidableEq V] [Fintype V] extends Regular V 5 where
  m : V → V
  inv : Function.Involutive m
  nonedge : ∀ x, m x ∉ red x
  misses : ∀ x, missed red x = {m x}

namespace Cover

variable [Fintype V] (C : Cover V)

/-- Same-sheet adjacency for the chosen representatives of two fibers. -/
def pos (x y : V) := y ∈ C.red x

/-- Adjacency after switching one representative to its mate. -/
def neg (x y : V) := y ∈ C.red (C.m x)

theorem rev {x y} (h : C.pos x y) : C.pos y x := C.symm.mp h

theorem separate {x z} (hx : C.pos x z) (hz : C.neg x z) : False := by
  have h : C.m x ∈ missed C.red x := by rw [C.misses]; exact mem_singleton_self _
  have := card_pos.mpr (show (C.red (C.m x) ∩ C.red x).Nonempty from
    ⟨z, mem_inter.mpr ⟨hz,hx⟩⟩)
  exact (Nat.ne_of_gt this) (mem_missed.mp h).2

theorem distinct {o x y} (hx : x ∈ C.red o) (hy : y ∈ C.red o) : y ≠ C.m x := by
  rintro rfl
  exact C.separate (C.rev hx) (C.rev hy)

theorem common {x y} (ne : y ≠ x) (nm : y ≠ C.m x) :
    ∃ z, C.pos x z ∧ C.pos y z := by
  have h : (C.red y ∩ C.red x).card ≠ 0 := by
    intro e
    have := mem_missed.mpr ⟨ne,e⟩
    rw [C.misses, mem_singleton] at this
    contradiction
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

theorem only_common {x y z w} (ne : x ≠ y)
    (xz : C.pos x z) (yz : C.pos y z) (xw : C.pos x w) (yw : C.pos y w) : z = w :=
  card_le_one.mp (C.c4 ne) z (mem_inter.mpr ⟨xz,yz⟩) w (mem_inter.mpr ⟨xw,yw⟩)

/-- Counting three-step walks gives commutation with the fiber involution. -/
theorem reverse_neg {x y} (h : C.neg x y) : C.neg y x := by
  have ex (S T : Finset V) :
      ∑ v ∈ T, (C.red v ∩ S).card = ∑ w ∈ S, (C.red w ∩ T).card := by
    have count (z) (U : Finset V) :
        (C.red z ∩ U).card = ∑ w ∈ U, if w ∈ C.red z then 1 else 0 := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
    simp_rw [count]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => if_congr C.symm rfl rfl
  have a := endpoints C.red C.c4 x (C.red y)
  have b := endpoints C.red C.c4 y (C.red x)
  rw [ex, C.misses, C.degree, C.degree, if_congr (C.symm (x := y) (y := x)) rfl rfl,
    if_congr (C.symm (x := y) (y := x)) rfl rfl] at a
  rw [C.degree, C.degree, C.misses] at b
  have p := card_pos.mpr (show (C.red y ∩ {C.m x}).Nonempty from
    ⟨_,mem_inter.mpr ⟨C.rev h,mem_singleton_self _⟩⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (C.red x ∩ {C.m y}).card by omega)
  obtain ⟨exz,zy⟩ := mem_inter.mp hz
  rw [mem_singleton] at zy
  exact C.rev (zy ▸ exz : C.pos x (C.m y))

theorem turn {x y} (h : C.pos x y) : C.neg (C.m x) y := by
  unfold neg
  rw [C.inv]
  exact h

theorem flip {x y} (h : C.pos x y) : C.pos (C.m x) (C.m y) :=
  C.rev (C.reverse_neg (C.turn h))

theorem positive (o) : Pairing (C.red o) C.pos where
  irr := C.loopless
  sym := C.rev
  partner := by
    intro x hx
    exact C.common (show x ≠ o by rintro rfl; exact C.loopless _ hx)
      (by rintro rfl; exact C.nonedge _ hx)
  unique := by
    intro x y z hx hy hz xy xz
    exact C.only_common (show o ≠ x by rintro rfl; exact C.loopless _ hx) hy xy hz xz

theorem negative (o) : Pairing (C.red o) C.neg where
  irr := fun x h => C.nonedge x (C.rev h)
  sym := C.reverse_neg
  partner := by
    intro x hx
    apply C.common
    · rintro rfl
      exact C.nonedge x (C.rev hx)
    · exact C.inv.injective.ne (by rintro rfl; exact C.loopless _ hx)
  unique := by
    intro x y z hx hy hz xy xz
    exact C.only_common (show o ≠ C.m x by rintro rfl; exact C.nonedge _ (C.rev hx)) hy xy hz xz

/-- The label records a neighbor on the rim and one on the opposite rim. -/
def label (i j w : V) := C.pos i w ∧ C.neg j w

theorem exterior {o i j} (hi : i ∈ C.red o) (hj : j ∈ C.red o) (ne : i ≠ j) :
    ∃ w, C.label i j w :=
  C.common (Ne.symm (C.distinct hj hi)) (C.inv.injective.ne ne.symm)

theorem swap {i j w} (h : C.label i j w) : C.label j i (C.m w) :=
  ⟨C.rev (C.reverse_neg h.2), C.flip h.1⟩

theorem different_label {o i j k w v} (hi : i ∈ C.red o) (hj : j ∈ C.red o)
    (hk : k ∈ C.red o) (hw : C.label i j w) (hv : C.label i k v) (ne : j ≠ k) : w ≠ v := by
  rintro rfl
  have eq := C.only_common (C.inv.injective.ne ne) hw.2 hv.2
    (C.flip (C.rev hj)) (C.flip (C.rev hk))
  exact C.separate hi (C.rev (eq ▸ hw.1 : C.pos i (C.m o)))

theorem off_center {o i j w} (hj : j ∈ C.red o) (hw : C.label i j w) : w ≠ o := by
  rintro rfl
  exact C.separate (C.rev hj) hw.2

theorem different_first {o i j k l w v} (hi : i ∈ C.red o) (hj : j ∈ C.red o)
    (hk : k ∈ C.red o) (hw : C.label i j w) (hv : C.label k l v) (ne : i ≠ k) : w ≠ v := by
  rintro rfl
  exact C.off_center hj hw (C.only_common ne hw.1 hv.1 (C.rev hi) (C.rev hk))

/-- The vertex labeled (i,j) avoids the three known neighbors of i
when neither of the two indicated edges is present. -/
theorem outside {o i j p n w} (hj : j ∈ C.red o) (hw : C.label i j w)
    (a : ¬ C.neg p j) (b : ¬ C.pos n j) : w ≠ o ∧ w ≠ p ∧ w ≠ C.m n := by
  refine ⟨C.off_center hj hw, ?_, ?_⟩
  · rintro rfl
    exact a (C.reverse_neg hw.2)
  · rintro rfl
    have := C.flip (show C.pos (C.m j) (C.m n) from hw.2)
    rw [C.inv,C.inv] at this
    exact b (C.rev this)

/-- At the rim vertex i, the center is paired with p in the first
matching and with the mate of n in the second. In each matching two
known edges force the third, determining the edges to the opposite label. -/
theorem force {o i p n k v u w}
    (hi : i ∈ C.red o) (hp : p ∈ C.red o) (hn : n ∈ C.red o) (hk : k ∈ C.red o)
    (ip : C.pos i p) (ineg : C.neg i n) (pk : p ≠ k) (nk : n ≠ k)
    (a : ¬ C.neg p k) (b : ¬ C.pos n k)
    (hv : C.label i p v) (hu : C.label i n u) (hw : C.label i k w) :
    C.pos v w ∧ C.neg u w := by
  have P := C.positive o
  have Q := C.negative o
  have inp : i ≠ p := by rintro rfl; exact P.irr _ ip
  have inn : i ≠ n := by rintro rfl; exact Q.irr _ ineg
  have pn : p ≠ n := by rintro rfl; exact C.separate ip ineg
  have ov := C.outside hp hv (Q.irr p) (show ¬ C.pos n p from
    fun h => inn (P.unique hp hi hn (C.rev ip) (C.rev h)))
  have ou := C.outside hn hu (show ¬ C.neg p n from
    fun h => inp (Q.unique hn hi hp (Q.sym ineg) (Q.sym h))) (P.irr n)
  have ow := C.outside hk hw a b
  have vu := C.different_label hi hp hn hv hu pn
  have vw := C.different_label hi hp hk hv hw pk
  have uw := C.different_label hi hn hk hu hw nk
  have oi : o ∈ C.red i := C.rev hi
  have mn : C.m n ∈ C.red i := C.rev (Q.sym ineg)
  have om : o ≠ C.m n := by rintro rfl; exact C.nonedge _ (C.rev hn)
  have op : o ≠ p := by rintro rfl; exact C.loopless _ hp
  constructor
  · exact (C.positive i).last_pair (C.degree i) oi ip mn hu.1 hv.1 hw.1 hp hu.2
      om ou.1.symm (by simp [ov.1,ov.2.1,ov.2.2,vu])
      (by simp [ow.1,ow.2.1,ow.2.2,uw.symm]) vw
  · exact (C.negative i).last_pair (C.degree i) oi mn ip hv.1 hu.1 hw.1 (C.flip hn) hv.2
      op ov.1.symm (by simp [ou.1,ou.2.1,ou.2.2,vu.symm])
      (by simp [ow.1,ow.2.1,ow.2.2,vw.symm]) uw

include C in
/-- The labels (a,b), (a,d), (d,e), (e,b) form a red quadrilateral. -/
theorem impossible (o : V) : False := by
  have P := C.positive o
  have Q := C.negative o
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C.red o).card by rw [C.degree]; decide)
  obtain ⟨b,hb,c,hc,d,hd,e,he,f,hf,ab,bc,cd,de,ef,fa,ad,be,bd,ae,ce,fd⟩ :=
    P.cycle Q C.separate (C.degree o) ha
  have ab' : a ≠ b := by rintro rfl; exact P.irr _ ab
  have de' : d ≠ e := by rintro rfl; exact Q.irr _ de
  have ac : a ≠ c := by rintro rfl; exact C.separate ab (Q.sym bc)
  have bf : b ≠ f := by rintro rfl; exact C.separate ab (Q.sym fa)
  have cd' : c ≠ d := by rintro rfl; exact P.irr _ cd
  have ef' : e ≠ f := by rintro rfl; exact P.irr _ ef
  obtain ⟨x,hx⟩ := C.exterior ha hb ab'
  obtain ⟨y,hy⟩ := C.exterior hd he de'
  obtain ⟨z,hz⟩ := C.exterior ha hd ad
  obtain ⟨w,hw⟩ := C.exterior he hb be.symm
  obtain ⟨u,hu⟩ := C.exterior hb hc (show b ≠ c by rintro rfl; exact Q.irr _ bc)
  obtain ⟨v,hv⟩ := C.exterior hf ha (show f ≠ a by rintro rfl; exact Q.irr _ fa)
  obtain ⟨s,hs⟩ := C.exterior hc hd cd'
  obtain ⟨t,ht⟩ := C.exterior he hf ef'
  have xz := (C.force ha hb hf hd ab (Q.sym fa) bd fd
    (fun h => cd' (Q.unique hb hc hd bc h))
    (fun h => de' (P.unique hf hd he h (P.sym ef))) hx (C.swap hv) hz).1
  have xw := (C.force hb ha hc he (P.sym ab) bc ae ce
    (fun h => ef' (Q.unique ha he hf h (Q.sym fa)))
    (fun h => de' (P.unique hc hd he cd h)) (C.swap hx) hu (C.swap hw)).1
  have yz := (C.force hd hc he ha (P.sym cd) de ac.symm ae.symm
    (fun h => ab' (Q.unique hc ha hb h (Q.sym bc)))
    (fun h => (show f ≠ a by rintro rfl; exact Q.irr _ fa) (P.unique he hf ha ef h))
    (C.swap hs) hy (C.swap hz)).2
  have yw := (C.force he hf hd hb ef (Q.sym de) bf.symm bd.symm
    (fun h => ab' (Q.unique hf ha hb fa h))
    (fun h => (show b ≠ c by rintro rfl; exact Q.irr _ bc) (P.unique hd hb hc h (P.sym cd)))
    ht (C.swap hy) hw).2
  replace xw := C.flip xw
  replace yz := C.flip yz
  unfold neg at yw
  rw [C.inv,C.inv] at xw yz
  rw [C.inv] at yw
  exact C.different_first ha hd he hz hw ae
    (C.only_common (C.different_first ha hb hd hx hy ad) xz yz xw yw)

end Cover

theorem Regular.five [Fintype V] (B : Regular V 5) (size : Fintype.card V = 32) : False := by
  obtain ⟨m,inv,edge,fixed,miss⟩ := B.matching (t := 1) size (by decide) (by decide)
  have diff (x) : m x ≠ x := mt (fixed x).mp (by decide)
  have eq (x) : missed B.red x = {m x} := by
    ext y
    rw [mem_missed, mem_singleton]
    exact ⟨fun h => (miss x y h.1).mp h.2, by
      rintro rfl
      exact ⟨diff x, (miss x _ (diff x)).mpr rfl⟩⟩
  let C : Cover V := ⟨B,m,inv,edge,eq⟩
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact C.impossible o

end OddBooks

theorem r_c4_b20_le_31 : C4BookGraph 31 20 → False := by
  apply OddBooks.sub0 5 (by decide) (by decide)
  intro B
  exact B.five (by rw [Fintype.card_option, Fintype.card_fin]; decide)

theorem r_c4_b20_eq_31 : IsExactC4Book 20 31 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨r_c4_book_prime_power_sub0_ge (ZMod 5) (q := 5) (ZMod.card 5), r_c4_b20_le_31⟩

/-- The upper bound does not require the existence of a finite field. -/
theorem r_c4_book_sub0_le (q : ℕ) (hq : 4 ≤ q) :
    C4BookGraph (q^2 + q + 1) (q^2 - q) → False := by
  rcases Nat.even_or_odd q with even|odd
  · exact r_c4_book_even_sub0_le q even hq
  by_cases e : q = 5
  · subst q; exact r_c4_b20_le_31
  apply r_c4_book_odd_sub0_le q odd
  obtain ⟨k,hk⟩ := odd
  omega

theorem r_c4_book_prime_power_sub0_exact (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (size : Fintype.card F = q) (hq : 4 ≤ q) :
    IsExactC4Book (q^2 - q) (q^2 + q + 1) :=
  ⟨r_c4_book_prime_power_sub0_ge F size, r_c4_book_sub0_le q hq⟩

theorem r_c4_book_all_prime_powers_sub0_exact (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a)
    (hq : 4 ≤ p^a) : IsExactC4Book ((p^a)^2 - p^a) ((p^a)^2 + p^a + 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p a)
  apply r_c4_book_prime_power_sub0_exact (GaloisField p a) _ hq
  rw [← Nat.card_eq_fintype_card, GaloisField.card p a (by omega)]

theorem r_c4_b42_eq_57 : IsExactC4Book 42 57 :=
  r_c4_book_all_prime_powers_sub0_exact 7 1 (by decide) (by decide) (by decide)

theorem r_c4_b72_eq_91 : IsExactC4Book 72 91 :=
  r_c4_book_all_prime_powers_sub0_exact 3 2 (by decide) (by decide) (by decide)

theorem r_c4_b110_eq_133 : IsExactC4Book 110 133 :=
  r_c4_book_all_prime_powers_sub0_exact 11 1 (by decide) (by decide) (by decide)

theorem r_c4_b156_eq_183 : IsExactC4Book 156 183 :=
  r_c4_book_all_prime_powers_sub0_exact 13 1 (by decide) (by decide) (by decide)
