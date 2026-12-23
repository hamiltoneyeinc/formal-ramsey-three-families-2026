import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Quadrilaterals versus books

For q = 2^a with a ≥ 3 the Ramsey numbers for q² − q − 1 and q² − q
pages are q² + q and q² + q + 1, respectively.

* `C4BookGraph.walks` counts two-step endpoints. For even q ≥ 4, parity
  then forces vertices of degree q + 1 to have neighbors of degree q.
* `C4BookGraph.isolate` propagates isolation among the degree-q vertices.
* `OrthogonalPolarity` constructs the lower bounds in two coordinate charts
  and `C4BookGraph.of_finset` transfers them to numbered vertices.
-/

open Finset

/-- The red neighborhoods of a coloring with no red quadrilateral and no blue
book with n pages. At a blue edge the union of the two red neighborhoods
excludes both endpoints, so its complement has two more vertices than pages. -/
structure C4BookGraph (N n : ℕ) where
  red : Fin N → Finset (Fin N)
  loopless : ∀ x, x ∉ red x
  symm : ∀ {x y}, y ∈ red x ↔ x ∈ red y
  c4 : ∀ {x y}, x ≠ y → (red x ∩ red y).card ≤ 1
  pages : ∀ {x y}, x ≠ y → y ∉ red x →
    (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ z ∉ red x ∧ z ∉ red y).card < n

/-- A coloring exists one vertex below the threshold and none exists at it. -/
def IsExactC4Book (n N : ℕ) : Prop :=
  Nonempty (C4BookGraph (N - 1) n) ∧ (C4BookGraph N n → False)

namespace C4BookGraph

variable {N n : ℕ} (G : C4BookGraph N n)

theorem pages_iff {R : Fin N → Finset (Fin N)} (irr : ∀ x, x ∉ R x)
    (sym : ∀ {x y}, y ∈ R x ↔ x ∈ R y) {x y : Fin N} (hne : x ≠ y) (h : y ∉ R x) :
    (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ z ∉ R x ∧ z ∉ R y).card < n ↔
      N ≤ n + (R x ∪ R y).card + 1 := by
  have hx : x ∉ R y := mt sym.mp h
  have hset : (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ z ∉ R x ∧ z ∉ R y) =
      univ \ insert x (insert y (R x ∪ R y)) := by
    ext z
    simp [ne_eq]
  have hc := card_sdiff_add_card_eq_card (subset_univ (insert x (insert y (R x ∪ R y))))
  rw [card_insert_of_notMem (by simp [hne, irr, hx]),
    card_insert_of_notMem (by simp [irr, h]), card_univ, Fintype.card_fin] at hc
  rw [hset]
  omega

theorem book {x y : Fin N} (hne : x ≠ y) (h : y ∉ G.red x) :
    N ≤ n + (G.red x ∪ G.red y).card + 1 :=
  (pages_iff G.loopless G.symm hne h).mp (G.pages hne h)

/-- Vertices of degree exactly q. -/
def low (q : ℕ) := univ.filter fun x => (G.red x).card = q

/-- Number of neighbors of degree q. -/
def lowDegree (q : ℕ) (x : Fin N) := (G.red x ∩ G.low q).card

variable {q : ℕ}

theorem mem_low {x} : x ∈ G.low q ↔ (G.red x).card = q := by simp [low]

theorem exchange (S T : Finset (Fin N)) :
    ∑ y ∈ T, (G.red y ∩ S).card = ∑ z ∈ S, (G.red z ∩ T).card := by
  have count (x : Fin N) (U : Finset (Fin N)) :
      (G.red x ∩ U).card = ∑ y ∈ U, if y ∈ G.red x then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
  simp_rw [count]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => if_congr G.symm rfl rfl

theorem even_sum (S : Finset (Fin N)) :
    ∃ k : ℕ, ∑ y ∈ S, (G.red y ∩ S).card = k + k := by
  let f (x y : Fin N) : ℕ := if y ∈ G.red x ∧ x < y then 1 else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, f x y, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, inter_comm, ← filter_mem_eq_inter,
    ← Nat.cast_id (S.filter fun y => y ∈ G.red x).card, ← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  unfold f
  rcases lt_trichotomy x y with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst y; simp [G.loopless]
  · simp [h, not_lt_of_ge h.le, G.symm (x := y) (y := x)]

/-- Inside any set, two-step walks from x cannot repeat an endpoint other than x. -/
theorem walks {S : Finset (Fin N)} {x : Fin N} (hx : x ∈ S)
    {T : Finset (Fin N)} (ht : T ⊆ G.red x) :
    (∑ y ∈ T, (G.red y ∩ S).card) + 1 ≤ T.card + S.card := by
  rw [G.exchange S T, ← sum_erase_add _ _ hx, inter_eq_right.mpr ht]
  have h := sum_le_sum (s := S.erase x) (f := fun z => (G.red z ∩ T).card)
    (g := fun _ => 1) fun z hz =>
      (card_le_card (inter_subset_inter (Subset.refl _) ht)).trans
        (G.c4 (mem_erase.mp hz).1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_erase_of_mem hx] at h
  have := card_pos.mpr ⟨x, hx⟩
  omega

section Bounds

variable (gap : N = n + 2 * q + 1) (order : N ≤ q * (q + 1) + 1) (hq : 4 ≤ q)
include gap order

/-- A vertex below degree q would force minimum degree at least q + 1
in its blue neighborhood, too large for the two-step bound. -/
theorem min_degree (x : Fin N) : q ≤ (G.red x).card := by
  by_contra! h
  let S := (univ \ G.red x).erase x
  have hs : S.card = N - (G.red x).card - 1 := by
    dsimp [S]
    rw [card_erase_of_mem (by simp [G.loopless]), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
  have d (y) (hy : y ∈ S) : q + 1 ≤ (G.red y ∩ S).card := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hy
    have hxy := (mem_sdiff.mp hmem).2
    have he : G.red y ∩ S = G.red y \ G.red x := by
      ext z
      simp only [S, mem_inter, mem_erase, mem_sdiff, mem_univ, true_and]
      exact ⟨fun p => ⟨p.1, p.2.2⟩, fun p =>
        ⟨p.1, fun e => hxy (G.symm.mp (e ▸ p.1 : x ∈ G.red y)), p.2⟩⟩
    rw [he]
    have := G.book hne.symm hxy
    have := card_union_add_card_inter (G.red x) (G.red y)
    have hc := card_sdiff_add_card_inter (G.red y) (G.red x)
    rw [inter_comm] at hc
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hw := G.walks hy (inter_subset_left (s₁ := G.red y) (s₂ := S))
  have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => q + 1)
    (g := fun z => (G.red z ∩ S).card) fun z hz => d z (mem_inter.mp hz).2
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have hmul := Nat.mul_le_mul_right q (d y hy)
  rw [Nat.mul_add, Nat.mul_one] at hl
  rw [Nat.mul_comm (q + 1)] at hmul
  omega

omit order in
/-- Distinct lows with a common red neighbor must themselves be adjacent. -/
theorem low_adjacent {x y z : Fin N} (hx : x ∈ G.low q) (hy : y ∈ G.low q)
    (hne : x ≠ y) (hzx : z ∈ G.red x) (hzy : z ∈ G.red y) : y ∈ G.red x := by
  by_contra h
  have := G.book hne h
  have := G.mem_low.mp hx
  have := G.mem_low.mp hy
  have := card_union_add_card_inter (G.red x) (G.red y)
  have := card_pos.mpr (show (G.red x ∩ G.red y).Nonempty from
    ⟨z, mem_inter.mpr ⟨hzx, hzy⟩⟩)
  omega

omit order in
theorem at_most_two (x : Fin N) : G.lowDegree q x ≤ 2 := by
  unfold lowDegree
  by_contra! h
  obtain ⟨y, hy, z, hz, w, hw, hyz, hyw, hzw⟩ := two_lt_card.mp h
  obtain ⟨ry, ly⟩ := mem_inter.mp hy
  obtain ⟨rz, lz⟩ := mem_inter.mp hz
  obtain ⟨rw, lw⟩ := mem_inter.mp hw
  have hxy : x ≠ y := by rintro rfl; exact G.loopless x ry
  exact hzw (card_le_one.mp (G.c4 hxy) z
    (mem_inter.mpr ⟨rz, G.low_adjacent gap ly lz hyz (G.symm.mp ry) (G.symm.mp rz)⟩) w
    (mem_inter.mpr ⟨rw, G.low_adjacent gap ly lw hyw (G.symm.mp ry) (G.symm.mp rw)⟩))

theorem sum_lower (S : Finset (Fin N)) :
    S.card * (q + 1) ≤ (∑ y ∈ S, (G.red y).card) + (S ∩ G.low q).card := by
  have h := sum_le_sum (s := S) (f := fun _ => q + 1)
    (g := fun y => (G.red y).card + if y ∈ G.low q then 1 else 0) fun y _ => by
      have := G.min_degree gap order y
      split <;> rename_i h <;> rw [G.mem_low] at h <;> omega
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter] using h

include hq

theorem max_degree (x : Fin N) : (G.red x).card ≤ q + 1 := by
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have hl := G.sum_lower gap order (G.red x)
  have ha := G.at_most_two gap x
  unfold lowDegree at ha
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at hl
  by_contra! h
  have hm := Nat.mul_le_mul_left q h
  rw [Nat.mul_succ] at hm
  omega

theorem degree_high {x} (hx : x ∉ G.low q) : (G.red x).card = q + 1 := by
  rw [G.mem_low] at hx
  have := G.min_degree gap order x
  have := G.max_degree gap order hq x
  omega

variable (even : Even q)
include even

/-- At odd degree q + 1 at least one neighbor is missed by two-step walks, since
the neighborhood induces a matching. Equality leaves no other missed vertex. -/
theorem high {x} (hx : x ∉ G.low q) :
    q * (q + 1) + 2 ≤ N + G.lowDegree q x ∧ (G.lowDegree q x = 1 → ∀ z, z ≠ x → z ∉ G.red x →
      (G.red z ∩ G.red x).card = 1) := by
  have dx := G.degree_high gap order hq hx
  let c (z : Fin N) := (G.red z ∩ G.red x).card
  have sub : G.red x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl; exact G.loopless y hy, mem_univ _⟩
  have hi : ∑ z ∈ G.red x, c z ≤ q := by
    have hu := sum_le_sum (s := G.red x) (f := c) (g := fun _ => 1)
      fun z hz => G.c4 (mem_erase.mp (sub hz)).1
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, dx] at hu
    obtain ⟨k, hk⟩ := G.even_sum (G.red x)
    change ∑ z ∈ G.red x, c z = k + k at hk
    obtain ⟨m, hm⟩ := even
    omega
  let S := univ.erase x \ G.red x
  have hc : ∀ z ∈ S, c z ≤ 1 := fun z hz => G.c4 (mem_erase.mp (mem_sdiff.mp hz).1).1
  have hle := sum_le_sum (g := fun _ => 1) hc
  have hs : S.card = N - 1 - (q + 1) := by
    unfold S
    rw [card_sdiff_of_subset sub, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, dx]
  have hl : (q + 1) * (q + 1) ≤ (∑ z ∈ S, c z) + (∑ z ∈ G.red x, c z) + (q + 1) + G.lowDegree q x := by
    have h := G.sum_lower gap order (G.red x)
    have he := G.exchange univ (G.red x)
    simp only [inter_univ] at he
    rw [dx, he, ← sum_erase_add _ _ (mem_univ x), inter_self, dx, ← sum_sdiff sub] at h
    exact h
  have hu : ∑ z ∈ S, (1 : ℕ) = N - 1 - (q + 1) := by simp [hs]
  rw [Nat.add_mul, Nat.one_mul] at hl
  refine ⟨by omega, ?_⟩
  intro ha z hz hn
  exact (sum_eq_sum_iff_of_le (g := fun _ => 1) hc).mp (by omega) z
    (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz, mem_univ _⟩, hn⟩)

omit even hq

omit order in
theorem around_low {x} (hx : x ∈ G.low q) :
    ∑ y ∈ G.red x, G.lowDegree q y ≤ q + G.lowDegree q x := by
  unfold lowDegree
  rw [G.exchange, ← sum_erase_add _ _ hx, inter_self, G.mem_low.mp hx]
  have h := sum_le_sum (s := (G.low q).erase x)
    (f := fun z => (G.red z ∩ G.red x).card) (g := fun z => if z ∈ G.red x then 1 else 0)
    fun z hz => by
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      split
      · exact G.c4 hne
      · rename_i hn
        by_contra! h
        obtain ⟨w, hw⟩ := card_pos.mp h
        exact hn (G.low_adjacent gap hx hz hne.symm (mem_inter.mp hw).2 (mem_inter.mp hw).1)
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm] at h
  have := card_le_card (inter_subset_inter (Subset.refl (G.red x)) (erase_subset x (G.low q)))
  omega

omit gap order in
theorem incidences : ∑ y, G.lowDegree q y = (G.low q).card * q := by
  unfold lowDegree
  rw [G.exchange]
  simp only [inter_univ]
  exact sum_const_nat fun _ hx => G.mem_low.mp hx

omit order in
/-- Count ordered pairs of low neighbors, with repetitions, by their center
and then by their first vertex. -/
theorem low_pairs :
    2 * ((G.low q).card * q) ≤ 2 * N + ∑ x ∈ G.low q, G.lowDegree q x := by
  have hsq : ∑ y, G.lowDegree q y * G.lowDegree q y =
      ∑ x ∈ G.low q, ∑ y ∈ G.red x, G.lowDegree q y := by
    calc
      _ = ∑ y, ∑ _x ∈ G.red y ∩ G.low q, G.lowDegree q y := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, lowDegree]
      _ = _ := sum_comm' fun y x => by
        simp only [mem_univ, true_and, mem_inter, G.symm (x := y) (y := x)]
  have hu := sum_le_sum (s := G.low q) (fun _ hx => G.around_low gap hx)
  rw [sum_add_distrib] at hu
  have hl := sum_le_sum (s := univ) (f := fun y => G.lowDegree q y * 3)
    (g := fun y => G.lowDegree q y * G.lowDegree q y + 2) fun y _ => by
      have ha := G.at_most_two gap y
      have : G.lowDegree q y = 0 ∨ G.lowDegree q y = 1 ∨ G.lowDegree q y = 2 := by omega
      rcases this with h | h | h <;> simp [h]
  rw [← sum_mul, G.incidences (q := q), sum_add_distrib, hsq] at hl
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin] at hu hl
  omega

omit order in
theorem few_low : (G.low q).card * q ≤ N + (G.low q).card := by
  have h := sum_le_sum (s := G.low q) (fun x _ => G.at_most_two gap x)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have := G.low_pairs gap
  omega

omit order in
/-- Equality forces each low vertex to have two low neighbors. Its closed
low neighborhood is then a triangle, and these triangles partition the lows. -/
theorem three_dvd_low (sat : (G.low q).card * q = N + (G.low q).card) :
    3 ∣ (G.low q).card := by
  have cap (x) (_ : x ∈ G.low q) := G.at_most_two gap x
  have two : ∀ x ∈ G.low q, G.lowDegree q x = 2 := by
    apply (sum_eq_sum_iff_of_le cap).mp
    refine le_antisymm (sum_le_sum cap) ?_
    rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    have := G.low_pairs gap
    omega
  let C (x) := insert x (G.red x ∩ G.low q)
  have size (x) (hx : x ∈ G.low q) : (C x).card = 3 := by
    unfold C
    rw [card_insert_of_notMem (by simp [G.loopless])]
    exact congrArg Nat.succ (two x hx)
  rw [card_eq_sum_card_image C (G.low q)]
  apply dvd_sum
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  have fiber : (G.low q).filter (fun y => C y = C x) = C x := by
    ext y
    rw [mem_filter]
    constructor
    · rintro ⟨_, hy⟩
      rw [← hy]
      exact mem_insert_self _ _
    · intro hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨hx, rfl⟩
      obtain ⟨hxy, ly⟩ := mem_inter.mp hy
      refine ⟨ly, eq_of_subset_of_card_le ?_ ((size x hx).trans (size y ly).symm).le⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxy, ly⟩)
      obtain ⟨hyz, lz⟩ := mem_inter.mp hz
      by_cases he : z = x
      · exact mem_insert.mpr (.inl he)
      exact mem_insert_of_mem (mem_inter.mpr
        ⟨G.low_adjacent gap hx lz (Ne.symm he) hxy (G.symm.mp hyz), lz⟩)
  rw [fiber, size x hx]

include even hq

/-- If x has no low neighbor, each neighbor of x sees only x among the lows.
Every other low z must therefore meet all q of these neighbors by two-step
paths. The q intermediate vertices are distinct, and all are high. -/
theorem isolate {x} (hx : x ∈ G.low q) (ha : G.lowDegree q x = 0) :
    ∀ z ∈ G.low q, G.lowDegree q z = 0 := by
  have none : ∀ w ∈ G.red x, w ∉ G.low q := by
    intro w hw lw
    have := card_pos.mpr (show (G.red x ∩ G.low q).Nonempty from ⟨w, mem_inter.mpr ⟨hw, lw⟩⟩)
    unfold lowDegree at ha
    omega
  have unique (y) (hy : y ∈ G.red x) (w) (hw : w ∈ G.red y) (lw : w ∈ G.low q) : w = x := by
    by_contra hn
    exact none w (G.low_adjacent gap hx lw (Ne.symm hn) hy (G.symm.mp hw)) lw
  intro z hz
  by_cases hne : z = x
  · exact hne ▸ ha
  let T := G.red z \ G.low q
  have hl := sum_le_sum (s := G.red x) (f := fun _ => 1)
    (g := fun y => (G.red y ∩ T).card) fun y hy => by
      have m : x ∈ G.red y ∩ G.low q := mem_inter.mpr ⟨G.symm.mp hy, hx⟩
      have ay : G.lowDegree q y = 1 := by
        unfold lowDegree
        exact le_antisymm (card_le_one.mpr fun w hw u hu =>
          (unique y hy w (mem_inter.mp hw).1 (mem_inter.mp hw).2).trans
            (unique y hy u (mem_inter.mp hu).1 (mem_inter.mp hu).2).symm)
          (card_pos.mpr ⟨x, m⟩)
      have zy : z ≠ y := by rintro rfl; exact none z hy hz
      have h := (G.high gap order hq even (none y hy)).2 ay z zy fun e => hne (unique y hy z e hz)
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (G.red z ∩ G.red y).card by omega)
      obtain ⟨wz, wy⟩ := mem_inter.mp hw
      have nw : w ∉ G.low q := by
        intro lw
        have wx := unique y hy w wy lw
        exact none z (G.symm.mp (wx ▸ wz : x ∈ G.red z)) hz
      exact card_pos.mpr ⟨w, mem_inter.mpr ⟨wy, mem_sdiff.mpr ⟨wz, nw⟩⟩⟩
  have hu := sum_le_sum (s := T) (f := fun w => (G.red w ∩ G.red x).card)
    (g := fun _ => 1) fun w hw => G.c4 (by
      rintro rfl
      exact (mem_sdiff.mp hw).2 hx)
  rw [G.exchange] at hl
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, G.mem_low.mp hx] at hl hu
  have ht := card_sdiff_add_card_inter (G.red z) (G.low q)
  change T.card + G.lowDegree q z = _ at ht
  have := G.mem_low.mp hz
  omega

/-- The incidence budget left for edges among low vertices after counting
the required low neighbors of each high vertex. -/
theorem low_budget :
    (∑ x ∈ G.low q, G.lowDegree q x) + (G.low q)ᶜ.card * (q * (q + 1) + 2 - N) ≤
      (G.low q).card * q := by
  have bound := sum_le_sum (s := (G.low q)ᶜ) (f := fun _ => q * (q + 1) + 2 - N)
    (g := G.lowDegree q) fun y hy => by
      have := (G.high gap order hq even (mem_compl.mp hy)).1
      omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at bound
  rw [← G.incidences, ← sum_add_sum_compl (G.low q)]
  exact Nat.add_le_add_left bound _

omit even in
/-- Summing the degrees gives q times the order plus the number of high vertices. -/
theorem handshake : Even (N * q + (G.low q)ᶜ.card) := by
  obtain ⟨k, hk⟩ := G.even_sum univ
  simp only [inter_univ] at hk
  rw [← sum_add_sum_compl (G.low q),
    sum_const_nat (fun _ hx => G.mem_low.mp hx),
    sum_const_nat (fun _ hx => G.degree_high gap order hq (mem_compl.mp hx)),
    Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
    card_add_card_compl, Fintype.card_fin] at hk
  exact ⟨k, hk⟩

omit order hq even in
/-- Independent low vertices have disjoint red neighborhoods. -/
theorem independent_bound (all : ∀ z ∈ G.low q, G.lowDegree q z = 0) :
    (G.low q).card * q ≤ (G.low q)ᶜ.card := by
  have cap (y) : G.lowDegree q y ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨rz, lz⟩ := mem_inter.mp hz
    obtain ⟨rw, lw⟩ := mem_inter.mp hw
    by_contra hne
    have hzw := G.low_adjacent gap lz lw hne (G.symm.mp rz) (G.symm.mp rw)
    exact (Nat.ne_of_gt (card_pos.mpr ⟨w, mem_inter.mpr ⟨hzw, lw⟩⟩)) (all z lz)
  have last := sum_le_sum (s := (G.low q)ᶜ) (f := G.lowDegree q) (g := fun _ => 1) fun y _ => cap y
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at last
  rw [← G.incidences, ← sum_add_sum_compl (G.low q), sum_const_nat all, mul_zero, zero_add]
  exact last

omit order
include G

/-- At the smaller order each high vertex requires two low neighbors. -/
theorem impossible_sub1 (size : N = q * (q + 1)) : False := by
  have order : N ≤ q * (q + 1) + 1 := by omega
  have few := G.few_low gap
  have part := card_add_card_compl (G.low q)
  rw [Fintype.card_fin] at part
  have bound := G.low_budget gap order hq even
  rw [show q * (q + 1) + 2 - N = 2 by omega] at bound
  by_cases h : q = 4
  · subst q
    omega
  have := Nat.mul_le_mul_left (G.low q).card (show 5 ≤ q by omega)
  omega

/-- At the larger order parity forces exactly q + 1 lows. The incidence
count gives an isolated low, but isolation of all lows is impossible. -/
theorem impossible_sub0 (size : N = q * (q + 1) + 1) : False := by
  have order := size.le
  have few := G.few_low gap
  have part := card_add_card_compl (G.low q)
  rw [Fintype.card_fin] at part
  have bound := G.low_budget gap order hq even
  rw [show q * (q + 1) + 2 - N = 1 by omega, Nat.mul_one] at bound
  have lo : q < (G.low q).card := by
    by_contra! h
    have hm := Nat.mul_le_mul_right (q + 1) h
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  have hi : (G.low q).card ≤ q + 2 := by
    by_cases small : q = 4
    · subst q
      by_contra! h
      have := G.three_dvd_low (q := 4) gap (by omega)
      omega
    by_contra! h
    have hm := Nat.mul_le_mul_right (q - 1) (show q + 3 ≤ (G.low q).card by omega)
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.add_mul] at hm
    rw [Nat.mul_add, Nat.mul_one] at size
    omega
  have count : (G.low q).card = q + 1 := by
    obtain ⟨k, hk⟩ := G.handshake gap order hq
    obtain ⟨u, hu⟩ := even.mul_right (q + 1)
    obtain ⟨v, hv⟩ := even.mul_left N
    obtain ⟨m, hm⟩ := even
    omega
  rw [count, Nat.mul_comm (q + 1)] at bound
  obtain ⟨x, hx, ha⟩ : ∃ x ∈ G.low q, G.lowDegree q x = 0 := by
    by_contra! h
    have hl := sum_le_sum (s := G.low q) (f := fun _ => 1) (g := G.lowDegree q)
      fun x hx => Nat.one_le_iff_ne_zero.mpr (h x hx)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at hl
    omega
  have last := G.independent_bound gap (G.isolate gap order hq even hx ha)
  rw [count, Nat.mul_comm (q + 1)] at last
  omega

end Bounds

/-- Relabel the induced coloring on a finite set. Only the red neighborhood
union on blue edges needs a lower bound. -/
theorem of_finset {V : Type*} [DecidableEq V] (S : Finset V) (R : V → Finset V)
    (size : S.card = N) (irr : ∀ x, x ∉ R x)
    (sym : ∀ {x y}, y ∈ R x ↔ x ∈ R y)
    (cap : ∀ {x y}, x ≠ y → (R x ∩ R y).card ≤ 1)
    (bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ R x →
      N ≤ n + ((R x ∪ R y) ∩ S).card + 1) :
    Nonempty (C4BookGraph N n) := by
  let e := (S.equivFinOfCardEq size).symm
  let v (i : Fin N) : V := e i
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let T (A : Finset V) := univ.filter fun i => v i ∈ A
  have mem (i) (A) : i ∈ T A ↔ v i ∈ A := by simp [T]
  have count (A) : (T A).card = (A ∩ S).card := by
    refine card_bij (fun i _ => v i) (fun i hi =>
      mem_inter.mpr ⟨(mem i A).mp hi, (e i).property⟩) (fun _ _ _ _ h => inj h) ?_
    intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, (mem_inter.mp hx).2⟩
    have hv : v i = x := congrArg Subtype.val hi
    exact ⟨i, (mem i A).mpr (hv.symm ▸ (mem_inter.mp hx).1), hv⟩
  let r (i) := T (R (v i))
  have loop (i) : i ∉ r i := fun h => irr _ ((mem i _).mp h)
  have rev {i j} : j ∈ r i ↔ i ∈ r j := (mem j _).trans (sym.trans (mem i _).symm)
  refine ⟨⟨r, loop, rev, ?_, ?_⟩⟩
  · intro i j h
    have he : r i ∩ r j = T (R (v i) ∩ R (v j)) := by ext; simp [r, mem]
    rw [he, count]
    exact (card_le_card inter_subset_left).trans (cap (inj.ne h))
  · intro i j h hn
    apply (pages_iff loop rev h hn).mpr
    have he : r i ∪ r j = T (R (v i) ∪ R (v j)) := by ext; simp [r, mem]
    rw [he, count]
    exact bound _ (e i).property _ (e j).property (inj.ne h) (mt (mem j _).mpr hn)

end C4BookGraph

/-- The upper bound for q² − q − 1 pages uses only the parity and size of q. -/
theorem r_c4_book_even_sub1_le (q : ℕ) (even : Even q) (hq : 4 ≤ q)
    (G : C4BookGraph (q^2 + q) (q^2 - q - 1)) : False := by
  have hs : q^2 + q = q * (q + 1) := by ring
  have := Nat.mul_le_mul_left q hq
  rw [← sq] at this
  exact G.impossible_sub1 (q := q) (by omega) hq even hs

/-- The upper bound for q² − q pages also holds when q is not a prime power. -/
theorem r_c4_book_even_sub0_le (q : ℕ) (even : Even q) (hq : 4 ≤ q)
    (G : C4BookGraph (q^2 + q + 1) (q^2 - q)) : False := by
  have hs : q^2 + q + 1 = q * (q + 1) + 1 := by ring
  have := Nat.mul_le_mul_left q hq
  rw [← sq] at this
  exact G.impossible_sub0 (q := q) (by omega) hq even hs

namespace OrthogonalPolarity

/-- Points of PG(2,F) other than [0:0:1]. The two charts represent
[1:a:b] and [0:1:s], respectively. -/
abbrev Point (F : Type*) := (F × F) ⊕ F

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The polar line for xz' + zx' + yy' = 0, restricted to the two charts.
An absolute point still belongs to its own line. -/
def line : Point F → Finset (Point F)
  | .inl (a, b) => insert (.inr (-a)) (univ.image fun c => .inl (c, -(b + a * c)))
  | .inr s => univ.image fun d => .inl (-s, d)

@[simp] theorem affine_affine (a b c d : F) :
    Sum.inl (c, d) ∈ line (.inl (a, b)) ↔ b + d + a * c = 0 := by
  simp [line]
  constructor <;> intro h <;> linear_combination -h

@[simp] theorem affine_infty (a b s : F) :
    Sum.inr s ∈ line (.inl (a, b)) ↔ s = -a := by simp [line]

@[simp] theorem infty_affine (s a b : F) :
    Sum.inl (a, b) ∈ line (.inr s) ↔ a = -s := by simp [line, eq_comm]

@[simp] theorem infty_infty (s t : F) :
    Sum.inr t ∉ line (.inr s) := by simp [line]

theorem symmetric {x y : Point F} : y ∈ line x ↔ x ∈ line y := by
  have swap (a b : F) : a = -b ↔ b = -a := by constructor <;> rintro rfl <;> simp
  rcases x with ⟨a, b⟩ | s <;> rcases y with ⟨c, d⟩ | t
  · simp [add_comm b d, mul_comm a c]
  · exact (affine_infty a b t).trans ((swap t a).trans (infty_affine t a b).symm)
  · exact (infty_affine s c d).trans ((swap c s).trans (affine_infty c d s).symm)
  · simp

theorem affine_card (a b : F) :
    (line (.inl (a, b))).card = Fintype.card F + 1 := by
  rw [line, card_insert_of_notMem (by simp), card_image_of_injective, card_univ]
  exact fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)

theorem infty_card (s : F) : (line (.inr s)).card = Fintype.card F := by
  rw [line, card_image_of_injective, card_univ]
  exact fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

/-- Distinct points at infinity have disjoint polars in the remaining charts. -/
theorem parallel {s t : F} (h : s ≠ t) :
    line (.inr s) ∩ line (.inr t) = ∅ := by
  ext z
  rcases z with ⟨a, b⟩ | u
  · simp only [mem_inter, infty_affine, notMem_empty, iff_false]
    exact fun ⟨hs, ht⟩ => h (neg_injective (hs.symm.trans ht))
  · simp

private theorem mixed (a b s : F) :
    (line (.inl (a, b)) ∩ line (.inr s)).card ≤ 1 := by
  apply card_le_one.mpr
  rintro (⟨c, d⟩ | t) hz (⟨e, f⟩ | u) hw <;> simp at hz hw ⊢
  obtain ⟨hd, rfl⟩ := hz
  obtain ⟨hf, rfl⟩ := hw
  exact ⟨rfl, by linear_combination hd - hf⟩

/-- Two distinct polar lines have at most one common point. -/
theorem line_inter {x y : Point F} (h : x ≠ y) : (line x ∩ line y).card ≤ 1 := by
  rcases x with ⟨a, b⟩ | s <;> rcases y with ⟨c, d⟩ | t
  · apply card_le_one.mpr
    rintro (⟨e, f⟩ | u) hz (⟨g, k⟩ | v) hw <;> simp at hz hw ⊢
    · obtain ⟨he, he'⟩ := hz
      obtain ⟨hg, hg'⟩ := hw
      have hac : a ≠ c := by
        rintro rfl
        exact h (by simp [show b = d by linear_combination he - he'])
      have heq : e = g := by
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (a - c) * (e - g) = 0 by
          linear_combination he - he' - hg + hg')).resolve_left (sub_ne_zero.mpr hac)
      subst g
      exact ⟨rfl, by linear_combination he - hg⟩
    · have ha := neg_injective (hw.1.symm.trans hw.2)
      subst c
      exact h (by simp [show b = d by linear_combination hz.1 - hz.2])
    · have ha := neg_injective (hz.1.symm.trans hz.2)
      subst c
      exact h (by simp [show b = d by linear_combination hw.1 - hw.2])
    · exact hz.1.trans hw.1.symm
  · exact mixed a b t
  · rw [inter_comm]
    exact mixed c d s
  · rw [parallel (fun e => h (congrArg Sum.inr e)), card_empty]
    exact Nat.zero_le _

/-- Removing the loops gives the red graph after one absolute point is deleted. -/
def red (x : Point F) := (line x).erase x

theorem loopless (x : Point F) : x ∉ red x := notMem_erase _ _

theorem symm {x y : Point F} : y ∈ red x ↔ x ∈ red y := by
  rw [red, red, mem_erase, mem_erase, ne_comm, symmetric]

theorem c4 {x y : Point F} (h : x ≠ y) : (red x ∩ red y).card ≤ 1 :=
  (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans (line_inter h)

theorem degree (x : Point F) : Fintype.card F ≤ (red x).card := by
  rcases x with ⟨a, b⟩ | s
  · rw [red, card_erase_eq_ite, affine_card]
    split <;> omega
  · rw [red, erase_eq_of_notMem (infty_infty s s), infty_card]

/-- For the first deletion, minimum degree and the codegree bound suffice. -/
theorem union_bound {x y : Point F} (h : x ≠ y) :
    2 * Fintype.card F ≤ (red x ∪ red y).card + 1 := by
  have := degree x
  have := degree y
  have := c4 h
  have := card_union_add_card_inter (red x) (red y)
  omega

variable [CharP F 2]

/-- The second deleted absolute point [1:0:0]. -/
def origin (F : Type*) [Zero F] : Point F := .inl (0, 0)

/-- The nucleus [0:1:0] lies on the polar of every absolute point. -/
def nucleus (F : Type*) [Zero F] : Point F := .inr 0

/-- In characteristic two the only absolute affine points have a = 0. -/
theorem full_degree {a : F} (b : F) (ha : a ≠ 0) :
    (red (.inl (a, b))).card = Fintype.card F + 1 := by
  have hn : Sum.inl (a, b) ∉ line (.inl (a, b)) := by
    simp [CharTwo.add_self_eq_zero, ha]
  rw [red, erase_eq_of_notMem hn, affine_card]

/-- Among the neighbors of the second deleted point, only the nucleus
can have degree below q + 1 before that deletion. -/
theorem neighbor_origin {x : Point F} (h : origin F ∈ red x) :
    (red x).card = Fintype.card F + 1 ∨ x = nucleus F := by
  rcases x with ⟨a, b⟩ | s
  · left
    apply full_degree
    rintro rfl
    simp [red, origin] at h
    exact h.1 h.2.symm
  · right
    simp [red, origin] at h
    simp [nucleus, h]

/-- If a blue pair loses the origin from its red union, the union
already had at least 2q vertices. -/
theorem extra_vertex {x y : Point F} (hne : x ≠ y) (hn : y ∉ red x)
    (h : origin F ∈ red x) : 2 * Fintype.card F ≤ (red x ∪ red y).card := by
  have enough (hd : (red x).card = Fintype.card F + 1 ∨
      (red y).card = Fintype.card F + 1) : 2 * Fintype.card F ≤ (red x ∪ red y).card := by
    have := degree x
    have := degree y
    have := c4 hne
    have := card_union_add_card_inter (red x) (red y)
    omega
  rcases neighbor_origin h with hd | rfl
  · exact enough (.inl hd)
  rcases y with ⟨a, b⟩ | s
  · apply enough
    exact .inr (full_degree b (by simpa [red, nucleus] using hn))
  · have hs : (0 : F) ≠ s := fun e => hne (congrArg Sum.inr e)
    have disj : red (nucleus F) ∩ red (.inr s) = ∅ := by
      rw [nucleus, red, red, erase_eq_of_notMem (infty_infty 0 0),
        erase_eq_of_notMem (infty_infty s s), parallel hs]
    have := degree (nucleus F)
    have := degree (Sum.inr s)
    have hc := card_union_add_card_inter (red (nucleus F)) (red (.inr s))
    rw [disj, card_empty] at hc
    omega

theorem erase_union_bound {x y : Point F} (hne : x ≠ y) (hn : y ∉ red x) :
    2 * Fintype.card F ≤ ((red x ∪ red y).erase (origin F)).card + 1 := by
  by_cases h : origin F ∈ red x ∪ red y
  · rw [card_erase_add_one h]
    rcases mem_union.mp h with hx | hy
    · exact extra_vertex hne hn hx
    · rw [union_comm]
      exact extra_vertex hne.symm (mt symm.mpr hn) hy
  · rw [erase_eq_of_notMem h]
    exact union_bound hne

end OrthogonalPolarity

open OrthogonalPolarity in
/-- One absolute point can be removed over any finite field. -/
theorem r_c4_book_prime_power_sub0_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (size : Fintype.card F = q) :
    Nonempty (C4BookGraph (q^2 + q) (q^2 - q)) := by
  refine C4BookGraph.of_finset (univ : Finset (Point F)) red ?_ loopless symm c4 ?_
  · simp [Point, Fintype.card_sum, Fintype.card_prod, size, sq]
  · intro x _ y _ h _
    rw [inter_univ]
    have := union_bound h
    omega

open OrthogonalPolarity in
/-- Remove [0:0:1] and [1:0:0], retaining the nucleus. -/
theorem r_c4_book_char2_sub1_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {q : ℕ} (size : Fintype.card F = q) :
    Nonempty (C4BookGraph (q^2 + q - 1) (q^2 - q - 1)) := by
  refine C4BookGraph.of_finset (univ.erase (origin F)) red ?_ loopless symm c4 ?_
  · rw [card_erase_of_mem (mem_univ _)]
    simp [Point, Fintype.card_sum, Fintype.card_prod, size, sq]
  · intro x _ y _ h hn
    rw [inter_erase, inter_univ]
    have := erase_union_bound h hn
    omega

private theorem pow_two_parameter (a : ℕ) (ha : 3 ≤ a) : Even (2^a : ℕ) ∧ 8 ≤ 2^a := by
  constructor
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    exact ⟨2^b, by rw [pow_succ, Nat.mul_two]⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) ha

/-- For q = 2^a, the book with q² − q − 1 pages has threshold q² + q. -/
theorem r_c4_book_pow2_sub1_exact (a : ℕ) (ha : 3 ≤ a) :
    Nonempty (C4BookGraph ((2^a)^2 + 2^a - 1) ((2^a)^2 - 2^a - 1)) ∧
      (C4BookGraph ((2^a)^2 + 2^a) ((2^a)^2 - 2^a - 1) → False) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 a)
  obtain ⟨even, hq⟩ := pow_two_parameter a ha
  refine ⟨r_c4_book_char2_sub1_ge (GaloisField 2 a) ?_,
    r_c4_book_even_sub1_le _ even (by omega)⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (by omega)]

/-- For q = 2^a, the book with q² − q pages has threshold q² + q + 1. -/
theorem r_c4_book_pow2_sub0_exact (a : ℕ) (ha : 3 ≤ a) :
    Nonempty (C4BookGraph ((2^a)^2 + 2^a) ((2^a)^2 - 2^a)) ∧
      (C4BookGraph ((2^a)^2 + 2^a + 1) ((2^a)^2 - 2^a) → False) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 a)
  obtain ⟨even, hq⟩ := pow_two_parameter a ha
  refine ⟨r_c4_book_prime_power_sub0_ge (GaloisField 2 a) ?_,
    r_c4_book_even_sub0_le _ even (by omega)⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (by omega)]

theorem r_c4_b55_eq_72 : IsExactC4Book 55 72 :=
  r_c4_book_pow2_sub1_exact 3 (by decide)

theorem r_c4_b56_eq_73 : IsExactC4Book 56 73 :=
  r_c4_book_pow2_sub0_exact 3 (by decide)

theorem r_c4_b239_eq_272 : IsExactC4Book 239 272 :=
  r_c4_book_pow2_sub1_exact 4 (by decide)

theorem r_c4_b240_eq_273 : IsExactC4Book 240 273 :=
  r_c4_book_pow2_sub0_exact 4 (by decide)

theorem r_c4_b991_eq_1056 : IsExactC4Book 991 1056 :=
  r_c4_book_pow2_sub1_exact 5 (by decide)

theorem r_c4_b992_eq_1057 : IsExactC4Book 992 1057 :=
  r_c4_book_pow2_sub0_exact 5 (by decide)
