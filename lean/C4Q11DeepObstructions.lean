import C4Q11StructuralObstruction

/-!
# Small components of the defect graph

Commutation transfers a pair of defect neighbors contained in a red
neighborhood to the reverse pair. This pairs off the vertices outside
the triangular components. A second application controls the action
of the quotient on those components.

Only two component lists survive. Two defect steps partition either
list into 45 triples. The final reduction is an equivalence with a
finite problem on those triples. It leaves existence of the required
permutations open.
-/

open Finset OddFRS Q11
noncomputable section

open private Q11.commute Q11.reachable Q11.self_mem Q11.cycle_mem Q11.fiber
  Q11.inhabited Q11.partition_sum Q11.step Q11.uniform Q11.diagonal_empty
  Q11.row_sum Q11.balance Q11.two_steps from C4Q11StructuralObstruction

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111)

/-- Components consisting of a single defect triangle. -/
def small : Finset C := (cycles G).filter fun r => r.card = 3

private lemma transfer (i j : V) :
    ((frame G).D i ∩ G.red j).card = ((frame G).D j ∩ G.red i).card := by
  have e := congrArg (fun X : Matrix V V ℝ => X i j) (Q11.commute G)
  change (OddFRS.Graph.entry (frame G).D * OddFRS.Graph.entry G.red) i j =
    (OddFRS.Graph.entry G.red * OddFRS.Graph.entry (frame G).D) i j at e
  rw [Graph.entry_mul _ _ G.symm, Graph.entry_mul _ _ (frame G).symD, inter_comm (G.red i)] at e
  exact_mod_cast e

private lemma dmem {i j : V} (h : j ∈ (frame G).D i) : j ∈ cycle G i :=
  (Q11.reachable G).mpr (.single h)

private lemma star (i : V) (size : (cycle G i).card = 3) :
    insert i ((frame G).D i) = cycle G i := by
  apply eq_of_subset_of_card_le
  · intro j hj
    rcases mem_insert.mp hj with rfl|e
    · exact Q11.self_mem G _
    exact dmem G e
  rw [card_insert_of_notMem (fun m => ((frame G).memD.mp m).1 rfl),
    (frame G).two_missing, size]

private lemma complete {i j : V} (size : (cycle G i).card = 3)
    (hj : j ∈ cycle G i) (ne : j ≠ i) : j ∈ (frame G).D i := by
  rw [← star G i size, mem_insert] at hj
  exact hj.resolve_left ne

private lemma triangle_iff {i a b : V} (ab : a ≠ b) (e : (frame G).D i = {a,b}) :
    (cycle G i).card = 3 ↔ b ∈ (frame G).D a := by
  have ha : a ∈ (frame G).D i := by simp [e]
  have hb : b ∈ (frame G).D i := by simp [e]
  have a_ne_i := ((frame G).memD.mp ha).1
  have bi := ((frame G).memD.mp hb).1
  constructor
  · intro size
    apply complete G (i := a) (by rwa [Q11.step G ha]) _ ab.symm
    rw [Q11.step G ha]
    exact dmem G hb
  intro edge
  have pair {x y z : V} (hy : y ∈ (frame G).D x) (hz : z ∈ (frame G).D x)
      (ne : y ≠ z) : (frame G).D x = {y,z} := by
    refine (eq_of_subset_of_card_le (insert_subset hy (singleton_subset_iff.mpr hz)) ?_).symm
    rw [(frame G).two_missing, card_pair ne]
  have ea := pair ((frame G).symD.mp ha) edge bi.symm
  have eb := pair ((frame G).symD.mp hb) ((frame G).symD.mp edge) a_ne_i.symm
  have sub : cycle G i ⊆ {i,a,b} := by
    intro k hk
    have path := (Q11.reachable G).mp hk
    clear hk
    induction path with
    | refl => simp
    | @tail x y _ d ih =>
      simp only [mem_insert, mem_singleton] at ih
      rcases ih with rfl|rfl|rfl
      · rw [e] at d; exact mem_insert_of_mem d
      · rw [ea, mem_insert, mem_singleton] at d; rcases d with rfl|rfl <;> simp
      · rw [eb, mem_insert, mem_singleton] at d; rcases d with rfl|rfl <;> simp
  exact le_antisymm ((card_le_card sub).trans
    (card_eq_three.mpr ⟨i,a,b,a_ne_i.symm,bi.symm,ab,rfl⟩).le)
    (((q11_defect_cycle_lengths G).2 _ (Q11.cycle_mem G i)).1)

private lemma match_symm (i j : V) :
    (frame G).D i ⊆ G.red j ↔ (frame G).D j ⊆ G.red i := by
  have eq (x y : V) : (frame G).D x ⊆ G.red y ↔
      ((frame G).D x ∩ G.red y).card = 2 := by
    rw [← inter_eq_left]
    exact ⟨fun h => by rw [h, (frame G).two_missing],
      fun h => eq_of_subset_of_card_le inter_subset_left (by rw [h, (frame G).two_missing])⟩
  rw [eq, eq, transfer]

private lemma match_count (i : V) :
    #{j | (frame G).D i ⊆ G.red j} = if (cycle G i).card = 3 then 0 else 1 := by
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp ((frame G).two_missing i)
  have f : univ.filter (fun j => (frame G).D i ⊆ G.red j) = G.red b ∩ G.red a := by
    ext j
    simp only [e, mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff, mem_inter]
    exact ⟨fun h => ⟨G.symm.mp h.2, G.symm.mp h.1⟩, fun h => ⟨G.symm.mp h.2, G.symm.mp h.1⟩⟩
  rw [f]
  have iff := (triangle_iff G ab e).trans (frame G).memD
  change (cycle G i).card = 3 ↔ b ≠ a ∧ (G.red b ∩ G.red a).card = 0 at iff
  have := G.c4 ab.symm
  split <;> omega

end Q11

/-- Each vertex off the defect triangles has a unique partner whose red
neighborhood contains its two defect neighbors. The pairing is symmetric. -/
theorem q11_defect_pairing (G : C4BookGraph 135 111) :
    (∀ i j, (frame G).D i ⊆ G.red j ↔ (frame G).D j ⊆ G.red i) ∧
    ∀ i, #{j | (frame G).D i ⊆ G.red j} = if (cycle G i).card = 3 then 0 else 1 :=
  ⟨match_symm G, match_count G⟩

theorem q11_odd_defect_triangles (G : C4BookGraph 135 111) :
    Odd (small G).card := by
  let f (i j : Fin 135) : ℕ := if (frame G).D i ⊆ G.red j ∧ i < j then 1 else 0
  let n := ∑ i, ∑ j, f i j
  have even : ∑ i, (if (cycle G i).card = 3 then 0 else 1 : ℕ) = n + n := by
    unfold n
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← match_count, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have no : ¬ (frame G).D i ⊆ G.red i := by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((frame G).D i).card by rw [(frame G).two_missing]; decide)
      exact fun h => q11_defect_cycles_independent G (.single ha) (h ha)
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, not_lt_of_ge h.le]
    · subst j; simp [f, no]
    · simp [f, h, not_lt_of_ge h.le, match_symm G j i]
  have total : ∑ i, (if (cycle G i).card = 3 then 1 else 0 : ℕ) = (small G).card * 3 := by
    rw [Q11.partition_sum G, ← sum_const_nat (s := small G) (f := Finset.card)
      (fun r hr => (mem_filter.mp hr).2), small, sum_filter]
    refine sum_congr rfl fun r hr => ?_
    rw [univ_inter, sum_const_nat (m := if r.card = 3 then 1 else 0)
      (fun i hi => by rw [(Q11.fiber G hr i).mp hi])]
    split <;> simp
  have eq := congrArg₂ (· + ·) even total
  rw [← sum_add_distrib, sum_const_nat (m := 1) (fun i _ => by split <;> rfl),
    card_univ, Fintype.card_fin] at eq
  exact ⟨(small G).card / 2, by omega⟩

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111) {r s : C}

/-- Vertices of triangular defect components. -/
def short : C := univ.filter fun i => (cycle G i).card = 3

private lemma isShort {i : V} : i ∈ short G ↔ (cycle G i).card = 3 := by
  simp [short]

private lemma corner {a b c : V} (ha : a ∈ (frame G).D b)
    (hc : c ∈ (frame G).D b) (ne : a ≠ c) :
    (frame G).D b = {a,c} := by
  refine (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hc)) ?_).symm
  rw [(frame G).two_missing, card_pair ne]

private lemma otherD {a b : V} (h : a ∈ (frame G).D b) :
    ∃ c ∈ (frame G).D b, a ≠ c := by
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp ((frame G).two_missing b)
  rw [e, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨y, by simp [e],ne⟩
  exact ⟨x, by simp [e],ne.symm⟩

private lemma push {i x a : V} (hx : x ∈ G.red i) (ha : a ∈ (frame G).D i) :
    ∃ y ∈ (frame G).D x, y ∈ G.red a := by
  have p := card_pos.mpr (show ((frame G).D a ∩ G.red x).Nonempty from
    ⟨i, mem_inter.mpr ⟨(frame G).symD.mp ha, G.symm.mp hx⟩⟩)
  rw [transfer] at p
  obtain ⟨y,hy⟩ := card_pos.mp p
  exact ⟨y, mem_inter.mp hy⟩

-- Along any three consecutive defect steps without reversal, a red
-- neighbor on a triangle reappears after the third step.
private lemma repeats {i a b c x : V}
    (ia : a ∈ (frame G).D i) (ab : b ∈ (frame G).D a) (bc : c ∈ (frame G).D b)
    (ib : i ≠ b) (ac : a ≠ c) (xs : x ∈ short G) (hx : x ∈ G.red i) :
    x ∈ G.red c := by
  obtain ⟨y,xy,ay⟩ := push G hx ia
  obtain ⟨z,yz,xz⟩ := otherD G ((frame G).symD.mp xy)
  have size := (isShort G).mp xs
  have xz' : z ∈ (frame G).D x := by
    apply complete G size _ xz.symm
    rw [← Q11.step G xy]
    exact dmem G yz
  obtain ⟨b',hb',bz⟩ := push G (G.symm.mp ay) yz
  rw [corner G ((frame G).symD.mp ia) ab ib, mem_insert, mem_singleton] at hb'
  rcases hb' with rfl|rfl
  · exact ((frame G).no_common xz' (G.symm.mp hx) bz).elim
  obtain ⟨c',hc',cx⟩ := push G bz ((frame G).symD.mp xz')
  rw [corner G ((frame G).symD.mp ab) bc ac, mem_insert, mem_singleton] at hc'
  rcases hc' with rfl|rfl
  · exact ((frame G).no_common xy cx (G.symm.mp ay)).elim
  exact G.symm.mp cx

private lemma short_bound {i : V} (hi : i ∉ short G) :
    (G.red i ∩ short G).card ≤ 1 := by
  obtain ⟨a,ia⟩ := card_pos.mp (show 0 < ((frame G).D i).card by rw [(frame G).two_missing]; decide)
  obtain ⟨b,ab,ib⟩ := otherD G ((frame G).symD.mp ia)
  obtain ⟨c,bc,ac⟩ := otherD G ((frame G).symD.mp ab)
  have ic : i ≠ c := by
    rintro rfl
    apply hi
    rw [isShort, ← Q11.step G ia, triangle_iff G ib (corner G ((frame G).symD.mp ia) ab ib)]
    exact (frame G).symD.mp bc
  refine le_trans (card_le_card ?_) (G.c4 ic)
  intro x h
  obtain ⟨hx,xs⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨hx, repeats G ia ab bc ib ac xs hx⟩

private lemma small_bound (hs : s ∈ small G) (i : V) :
    (G.red i ∩ s).card ≤ 1 := by
  obtain ⟨hs,sz⟩ := mem_filter.mp hs
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨ix,xs⟩ := mem_inter.mp hx
  obtain ⟨iy,ys⟩ := mem_inter.mp hy
  have eq := (Q11.fiber G hs x).mp xs
  by_contra ne
  exact (frame G).no_common (complete G (i := x) (j := y) (by rwa [eq])
    (by rwa [eq]) (Ne.symm ne)) (G.symm.mp ix) (G.symm.mp iy)

end Q11

theorem q11_short_neighbor_bound (G : C4BookGraph 135 111) {i : Fin 135} (hi : i ∉ short G) :
    (G.red i ∩ short G).card ≤ 1 := short_bound G hi

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111) {r s t : C}

private lemma cyc (h : r ∈ small G) : r ∈ cycles G := (mem_filter.mp h).1
private lemma len (h : r ∈ small G) : r.card = 3 := (mem_filter.mp h).2

private lemma short_iff (hr : r ∈ cycles G) {i : V} (hi : i ∈ r) :
    i ∈ short G ↔ r ∈ small G := by
  rw [isShort, (Q11.fiber G hr i).mp hi, small, mem_filter, and_iff_right hr]

private lemma canonical (hr : r ∈ cycles G) (hs : s ∈ cycles G) :
    M G r s = 0 ↔ M G s r = 0 := by
  have a := (card_pos.mpr (Q11.inhabited G hr)).ne'
  have b := (card_pos.mpr (Q11.inhabited G hs)).ne'
  simpa only [mul_eq_zero, a, b, false_or] using
    (congrArg (· = 0) (Q11.balance G hr hs) |>.to_iff)

private lemma binary (hr : r ∈ cycles G) (hs : s ∈ small G) : M G r s ≤ 1 := by
  obtain ⟨i,hi⟩ := Q11.inhabited G hr
  rw [← Q11.uniform G hr (cyc G hs) hi]
  exact small_bound G hs i

private lemma sym (hr : r ∈ small G) (hs : s ∈ small G) : M G r s = M G s r := by
  have h := Q11.balance G (cyc G hr) (cyc G hs)
  rw [len G hr, len G hs] at h
  omega

/-- Degree in the quotient induced on the defect triangles. -/
def k (r : C) := ∑ s ∈ small G, M G r s

private lemma k_eq (hr : r ∈ cycles G) {i : V} (hi : i ∈ r) :
    k G r = (G.red i ∩ short G).card := by
  have h := Q11.partition_sum G (G.red i ∩ short G) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [h, k, small, sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have eq : G.red i ∩ short G ∩ s = if s.card = 3 then G.red i ∩ s else ∅ := by
    ext x
    by_cases hx : x ∈ s
    · split <;> rename_i h <;> simp [hx, short_iff G hs hx, small, hs, h]
    split <;> simp [hx]
  rw [eq]
  split
  · exact (Q11.uniform G hr hs hi).symm
  rfl

private lemma outside (ht : t ∈ cycles G) (big : t ∉ small G) : k G t ≤ 1 := by
  obtain ⟨i,hi⟩ := Q11.inhabited G ht
  rw [k_eq G ht hi]
  exact short_bound G (mt (short_iff G ht hi).mp big)

private lemma short_square (hr : r ∈ small G) (hs : s ∈ small G) :
    ∑ t ∈ small G, M G r t * M G t s = if r = s then k G r else 3 := by
  split
  · subst s
    apply sum_congr rfl
    intro t ht
    rw [sym G ht hr]
    have := binary G (cyc G hr) ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h|h <;> rw [h]
  rename_i ne
  have eq := Q11.two_steps G (cyc G hr) (cyc G hs)
  rw [if_neg ne, len G hs] at eq
  refine Eq.trans (sum_subset (show small G ⊆ cycles G from filter_subset _ _) ?_) eq
  intro t ht big
  have b := outside G ht big
  have le : M G t r + M G t s ≤ k G t := by
    calc
      _ = ∑ u ∈ ({r,s} : Finset C), M G t u := by rw [sum_pair ne]
      _ ≤ _ := sum_le_sum_of_subset (insert_subset hr (singleton_subset_iff.mpr hs))
  rw [mul_eq_zero, canonical G (cyc G hr) ht]
  omega

private lemma regular (hr : r ∈ small G) (hs : s ∈ small G) : k G r = k G s := by
  have expand (u v : C) (hu : u ∈ small G) (hv : v ∈ small G) :
      (∑ t ∈ small G, (∑ w ∈ small G, M G u w * M G w t) * M G t v) + 3 * M G u v =
        k G u * M G u v + 3 * k G v := by
    rw [← sum_erase_add _ _ hu, short_square G hu hu, if_pos rfl]
    have e (t) (ht : t ∈ (small G).erase u) :
        (∑ w ∈ small G, M G u w * M G w t) * M G t v = 3 * M G v t := by
      obtain ⟨ne,ht⟩ := mem_erase.mp ht
      rw [short_square G hu ht, if_neg ne.symm, sym G ht hv]
    rw [sum_congr rfl e, ← mul_sum, show k G v = _ from (sum_erase_add (small G) (M G v) hu).symm, sym G hv hu]
    ring
  have h := expand r s hr hs
  have h' := expand s r hs hr
  have cube :
      (∑ t ∈ small G, (∑ w ∈ small G, M G r w * M G w t) * M G t s) =
      (∑ t ∈ small G, (∑ w ∈ small G, M G s w * M G w t) * M G t r) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => sum_congr rfl fun w hw => ?_
    rw [sym G hr ht, sym G ht hw, sym G hw hs]
    ring
  rw [← cube, sym G hs hr] at h'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (binary G (cyc G hr) hs) with m|m <;>
    rw [m] at h h' <;> omega

private lemma short_card : (short G).card = (small G).card * 3 := by
  have eq := Q11.partition_sum G (short G) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  rw [eq, ← sum_const_nat (s := small G) (f := Finset.card) (fun _ h => len G h),
    small, sum_filter]
  refine sum_congr rfl fun r hr => ?_
  split
  · rename_i h
    rw [inter_eq_right.mpr (fun x hx => (short_iff G hr hx).mpr (mem_filter.mpr ⟨hr,h⟩))]
  rename_i h
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
    h (len G ((short_iff G hr (mem_inter.mp hx).2).mp (mem_inter.mp hx).1)))

private lemma budget (hr : r ∈ small G) :
    12 * (small G).card + (small G).card ≤ (small G).card * k G r + 45 := by
  have e := G.exchange (short G) univ
  simp only [inter_univ] at e
  have d (i : V) (_ : i ∈ short G) : (G.red i).card = 12 := (frame G).degree i
  have h (i : V) (hi : i ∈ short G) : (G.red i ∩ short G).card = k G r := by
    have c := Q11.cycle_mem G i
    rw [← k_eq G c (Q11.self_mem G i)]
    exact regular G ((short_iff G c (Q11.self_mem G i)).mp hi) hr
  rw [sum_const_nat d, ← sum_add_sum_compl (short G), sum_const_nat h] at e
  have le := sum_le_card_nsmul (short G)ᶜ (fun i => (G.red i ∩ short G).card) 1
    (fun i hi => short_bound G (mem_compl.mp hi))
  rw [smul_eq_mul, mul_one, card_compl, Fintype.card_fin, short_card] at le
  rw [short_card, mul_right_comm (small G).card 3 (k G r)] at e
  have := short_card G
  have b := card_le_univ (short G)
  rw [Fintype.card_fin, short_card] at b
  omega

private lemma params (hr : r ∈ small G) :
    (small G).card = 1 ∧ k G r = 0 ∨
    (small G).card = 5 ∧ k G r = 4 ∨
    (small G).card = 45 ∧ k G r = 12 := by
  have q : k G r * k G r + 3 = k G r + (small G).card * 3 := by
    have eq : k G r * k G r = ∑ s ∈ small G, ∑ t ∈ small G, M G r t * M G t s := by
      rw [sum_comm]
      conv_lhs => lhs; unfold k
      rw [sum_mul]
      exact sum_congr rfl fun t ht => by rw [← mul_sum, ← regular G ht hr]; rfl
    rw [eq, ← sum_erase_add _ _ hr, short_square G hr hr, if_pos rfl,
      sum_const_nat (m := 3) (fun s hs => by
        obtain ⟨ne,hs⟩ := mem_erase.mp hs
        rw [short_square G hr hs, if_neg ne.symm]), card_erase_of_mem hr]
    have := card_pos.mpr (show (small G).Nonempty from ⟨r,hr⟩)
    omega
  have b := budget G hr
  have lt : k G r < (small G).card := by
    unfold k
    rw [← sum_erase_add _ _ hr, Q11.diagonal_empty G (cyc G hr), add_zero]
    have h := sum_le_card_nsmul ((small G).erase r) (fun s => M G r s) 1
      (fun s hs => binary G (cyc G hr) (mem_erase.mp hs).2)
    rw [card_erase_of_mem hr, smul_eq_mul, mul_one] at h
    have := card_pos.mpr (show (small G).Nonempty from ⟨r,hr⟩)
    omega
  have le : k G r ≤ 12 := by
    rw [← Q11.row_sum G (cyc G hr)]
    exact sum_le_sum_of_subset (filter_subset _ _)
  interval_cases k G r <;> omega
end Q11

/-- All triangular components have the same internal quotient degree.
The count and degree have only three possibilities. -/
theorem q11_defect_triangle_parameters (G : C4BookGraph 135 111) :
    ((small G).card = 1 ∧ ∀ r ∈ small G, k G r = 0) ∨
    ((small G).card = 5 ∧ ∀ r ∈ small G, k G r = 4) ∨
    ((small G).card = 45 ∧ ∀ r ∈ small G, k G r = 12) := by
  obtain ⟨n,hn⟩ := q11_odd_defect_triangles G
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (small G).card by omega)
  rcases params G hr with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩
  · exact Or.inl ⟨c,fun s hs => (regular G hs hr).trans d⟩
  · exact Or.inr (Or.inl ⟨c,fun s hs => (regular G hs hr).trans d⟩)
  exact Or.inr (Or.inr ⟨c,fun s hs => (regular G hs hr).trans d⟩)

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111) {r s : C}

private structure Tour (r : C) (i : V) where
  v : ℕ → V
  start : v 0 = i
  edge : ∀ n, v (n+1) ∈ (frame G).D (v n)
  turn : ∀ n, v n ≠ v (n+2)
  period : Function.Periodic v r.card
  unique : ∀ a b, a < r.card → b < r.card → v a = v b → a = b
  distinct : ∀ n, 0 < n → n < r.card → v n ≠ i

private lemma tour (hr : r ∈ cycles G) {i : V} (hi : i ∈ r) : Nonempty (Tour G r i) := by
  let Dart := {p : V × V // p.2 ∈ (frame G).D p.1}
  have more (p : Dart) := otherD G ((frame G).symD.mp p.2)
  let succ (p : Dart) : Dart := ⟨(p.1.2, (more p).choose), (more p).choose_spec.1⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((frame G).D i).card by rw [(frame G).two_missing]; decide)
  let d : ℕ → Dart := fun n => succ^[n] ⟨(i,j),hj⟩
  let v (n : ℕ) := (d n).1.1
  have ds (n) : d (n+1) = succ (d n) := Function.iterate_succ_apply' _ _ _
  have start : v 0 = i := rfl
  have snd (n) : v (n+1) = (d n).1.2 := by unfold v; rw [ds]
  have edge (n) : v (n+1) ∈ (frame G).D (v n) := by rw [snd]; exact (d n).2
  have turn (n) : v n ≠ v (n+2) := by rw [snd, ds]; exact (more (d n)).choose_spec.2
  have near (n) : v (n+1) ≠ v n := ((frame G).memD.mp (edge n)).1
  have corner' (n) := corner G ((frame G).symD.mp (edge n)) (edge (n+1)) (turn n)
  have inside (n) : v n ∈ r := by
    rw [Q11.fiber G hr]
    induction n with
    | zero => exact (Q11.fiber G hr i).mp hi
    | succ n ih => exact (Q11.step G (edge n)).trans ih
  have rep : ∃ n : ℕ, ∃ m < n, v n = v m := by
    obtain ⟨a,ha,b,hb,ab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (r.card + 1)) (t := r) (f := v) (by rw [card_range]; omega)
      (fun x _ => inside x)
    rcases lt_or_gt_of_ne ab with h|h
    · exact ⟨b,a,h,he.symm⟩
    exact ⟨a,b,h,he⟩
  classical
  let N := Nat.find rep
  obtain ⟨m,hm,eq⟩ := (show ∃ m < N, v N = v m from Nat.find_spec rep)
  have inj {x y} (hx : x < N) (hy : y < N) (e : v x = v y) : x = y := by
    rcases lt_trichotomy x y with h|h|h
    · exact (Nat.find_min rep hy ⟨x,h,e.symm⟩).elim
    · exact h
    exact (Nat.find_min rep hx ⟨y,h,e⟩).elim
  have gap : m + 3 ≤ N := by
    have a : N ≠ m+1 := fun h => near m (h ▸ eq)
    have b : N ≠ m+2 := fun h => turn m (h ▸ eq.symm)
    omega
  have last : v (N-1) ∈ (frame G).D (v m) := by
    rw [← eq, (frame G).symD]
    simpa only [Nat.sub_add_cancel (show 1 ≤ N by omega)] using edge (N-1)
  have mz : m = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      rw [corner' m, mem_insert, mem_singleton] at last
      rcases last with h|h <;> have := inj (by omega) (by omega) h <;> omega
  subst m
  have ends : (frame G).D (v 0) = {v (N-1),v 1} :=
    corner G last (edge 0) (fun h => by have := inj (by omega) (by omega) h; omega)
  have periodic : Function.Periodic v N := by
    have f : v (N+1) = v 1 := by
      have h := edge N
      rw [eq, ends, mem_insert, mem_singleton] at h
      exact h.resolve_left (fun h' => turn (N-1) (by rw [show N-1+2 = N+1 by omega, h']))
    have ret : d N = d 0 := Subtype.ext (Prod.ext eq (by rw [← snd, ← snd]; exact f))
    intro n
    change (succ^[n+N] _).1.1 = _
    rw [Function.iterate_add_apply]
    change (succ^[n] (d N)).1.1 = _
    rw [ret]
    rfl
  have full : (range N).image v = r := by
    refine Subset.antisymm (image_subset_iff.mpr (fun n _ => inside n)) ?_
    have mem {n} (hn : n ≤ N) : v n ∈ (range N).image v := by
      rcases hn.eq_or_lt with h|h
      · rw [h,eq]; exact mem_image_of_mem _ (mem_range.mpr (by omega))
      exact mem_image_of_mem _ (mem_range.mpr h)
    intro x hx
    rw [← (Q11.fiber G hr i).mp hi, Q11.reachable] at hx
    induction hx with
    | refl => exact mem (by omega : 0 ≤ N)
    | @tail a b _ e ih =>
      obtain ⟨n,hn,rfl⟩ := mem_image.mp ih
      rw [mem_range] at hn
      cases n with
      | zero =>
        rw [ends, mem_insert, mem_singleton] at e
        rcases e with h|h <;> rw [h] <;> apply mem <;> omega
      | succ n =>
        rw [corner' n, mem_insert, mem_singleton] at e
        rcases e with h|h <;> rw [h] <;> apply mem <;> omega
  have sz : r.card = N := by
    rw [← full, card_image_of_injOn, card_range]
    exact fun _ hx _ hy e => inj (mem_range.mp hx) (mem_range.mp hy) e
  refine ⟨v,start,edge,turn,sz.symm ▸ periodic,?_,fun n pos lt h => ?_⟩
  · rw [sz]
    exact fun _ _ => inj
  rw [sz] at lt
  exact pos.ne (inj (by omega : 0 < N) lt (start.trans h.symm))

-- Sum the elementary identity along each of the two diagonals.
private lemma rectangle (f : ℕ → ℕ → ℕ)
    (h : ∀ a b, f (a+2) (b+1) + f a (b+1) = f (a+1) (b+2) + f (a+1) b)
    (u v a b : ℕ) :
    f (a+v+u) (b+u) + f a (b+v) = f (a+u) (b+v+u) + f (a+v) b := by
  have line (x y n : ℕ) :
      f (x+n+1) (y+1) + f x (y+n) = f (x+1) (y+n+1) + f (x+n) y := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      have t := ih (x+1) y
      have z := h x (y+n)
      rw [show x+1+n = x+n+1 by omega] at t
      simp only [← Nat.add_assoc, show (2 : ℕ) = 1+1 from rfl] at t z ⊢
      omega
  induction u with
  | zero => simp [add_comm]
  | succ u ih =>
    have w := line (a+u) (b+u) v
    rw [show a+u+v = a+v+u by omega, show b+u+v = b+v+u by omega] at w
    simp only [← Nat.add_assoc]
    omega

private lemma equal_steps {i j : V} (x : Tour G r i) (y : Tour G s j) (n : ℕ) :
    (if y.v n ∈ G.red (x.v (n+n)) then 1 else 0 : ℕ) +
      (if y.v n ∈ G.red i then 1 else 0) =
    (if y.v (n+n) ∈ G.red (x.v n) then 1 else 0) +
      (if j ∈ G.red (x.v n) then 1 else 0) := by
  let f (a b : ℕ) : ℕ := if y.v b ∈ G.red (x.v a) then 1 else 0
  have h (a b : ℕ) : f (a+2) (b+1) + f a (b+1) = f (a+1) (b+2) + f (a+1) b := by
    have e := transfer G (x.v (a+1)) (y.v (b+1))
    have pair (p q : V) (ne : p ≠ q) (S : C) :
        (({p,q} : C) ∩ S).card =
          (if q ∈ S then 1 else 0) + (if p ∈ S then 1 else 0) := by
      rw [← filter_mem_eq_inter, card_filter, sum_pair ne, add_comm]
    rw [corner G ((frame G).symD.mp (x.edge a)) (x.edge (a+1)) (x.turn a),
      corner G ((frame G).symD.mp (y.edge b)) (y.edge (b+1)) (y.turn b),
      pair _ _ (x.turn a), pair _ _ (y.turn b)] at e
    simpa only [f, @G.symm (y.v (b+1))] using e
  simpa only [f, zero_add, x.start, y.start] using rectangle f h n n 0 0

private lemma repeat_edge {i j : V} (x : Tour G r i) (hs : s ∈ cycles G) (hj : j ∈ s)
    {n : ℕ} (dv : s.card ∣ n) (edge : j ∈ G.red i) : j ∈ G.red (x.v n) := by
  obtain ⟨y⟩ := tour G hs hj
  obtain ⟨m,rfl⟩ := dv
  have p : Function.Periodic y.v (s.card * m) := by
    simpa only [Nat.cast_id, mul_comm] using y.period.nat_mul m
  have w := equal_steps G x y (s.card * m)
  have e : y.v (s.card*m) = j := by simpa only [zero_add,y.start] using p 0
  rw [p, e, if_pos edge] at w
  split_ifs at w <;> first | assumption | omega

/-- Two distinct red neighbors cannot both repeat before a full turn. -/
private lemma unique_shorter (hr : r ∈ cycles G) {i : V} (hi : i ∈ r)
    {n : ℕ} (pos : 0 < n) (lt : n < r.card) {j l : V}
    (hj : j ∈ G.red i) (hl : l ∈ G.red i)
    (dj : (cycle G j).card ∣ n) (dl : (cycle G l).card ∣ n) : j = l := by
  obtain ⟨x⟩ := tour G hr hi
  exact card_le_one.mp (G.c4 (x.distinct n pos lt)) j
    (mem_inter.mpr ⟨repeat_edge G x (Q11.cycle_mem G j) (Q11.self_mem G j) dj hj,hj⟩) l
    (mem_inter.mpr ⟨repeat_edge G x (Q11.cycle_mem G l) (Q11.self_mem G l) dl hl,hl⟩)

private lemma one_way (hr : r ∈ cycles G) (hs : s ∈ cycles G)
    (lt : s.card < r.card) (adj : M G r s ≠ 0) :
    M G r s = 1 ∧ s.card * M G s r = r.card := by
  have b : M G r s ≤ 1 := by
    obtain ⟨i,hi⟩ := Q11.inhabited G hr
    rw [← Q11.uniform G hr hs hi]
    refine card_le_one.mpr fun j hj l hl => ?_
    obtain ⟨hj,hjs⟩ := mem_inter.mp hj
    obtain ⟨hl,hls⟩ := mem_inter.mp hl
    exact unique_shorter G hr hi (card_pos.mpr (Q11.inhabited G hs)) lt hj hl
      (by rw [(Q11.fiber G hs j).mp hjs]) (by rw [(Q11.fiber G hs l).mp hls])
  have one : M G r s = 1 := by omega
  exact ⟨one, by rw [← Q11.balance G hr hs, one, mul_one]⟩

end Q11

theorem q11_unequal_cycle_edges (G : C4BookGraph 135 111)
    {r s : Finset (Fin 135)} (hr : r ∈ cycles G) (hs : s ∈ cycles G)
    (lt : s.card < r.card) (adj : M G r s ≠ 0) :
    M G r s = 1 ∧ s.card * M G s r = r.card :=
  one_way G hr hs lt adj

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111) {r s t x y : C}

private lemma size_bounds (hr : r ∈ cycles G) : 3 ≤ r.card ∧ r.card ≤ 27 :=
  ⟨((q11_defect_cycle_lengths G).2 r hr).1, ((q11_defect_cycle_lengths G).2 r hr).2.1⟩

private lemma eq_sym (hr : r ∈ cycles G) (hs : s ∈ cycles G) (e : r.card = s.card) :
    M G r s = M G s r := by
  have bal := Q11.balance G hr hs
  rw [← e] at bal
  exact Nat.eq_of_mul_eq_mul_left (card_pos.mpr (Q11.inhabited G hr)) bal

private lemma nonzero (hr : r ∈ cycles G) (hs : s ∈ cycles G) (adj : M G r s ≠ 0) :
    M G s r ≠ 0 := mt (canonical G hr hs).mpr adj

private lemma neighbor (hr : r ∈ cycles G) (hs : s ∈ cycles G)
    {i : V} (hi : i ∈ r) (adj : M G r s ≠ 0) : ∃ j ∈ G.red i, cycle G j = s := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (G.red i ∩ s).card by
    rw [Q11.uniform G hr hs hi]; omega)
  exact ⟨j, (mem_inter.mp hj).1, (Q11.fiber G hs j).mp (mem_inter.mp hj).2⟩

/-- Long components with a red edge to the specified defect triangle. -/
def layer (x : C) := (cycles G \ small G).filter fun r => M G r x ≠ 0

private lemma lh (h : r ∈ layer G x) :
    r ∈ cycles G ∧ r ∉ small G ∧ M G r x ≠ 0 :=
  ⟨(mem_sdiff.mp (mem_filter.mp h).1).1, (mem_sdiff.mp (mem_filter.mp h).1).2,
    (mem_filter.mp h).2⟩

private lemma long (h : r ∈ cycles G) (big : r ∉ small G) : 3 < r.card :=
  lt_of_le_of_ne (size_bounds G h).1 (fun e => big (mem_filter.mpr ⟨h,e.symm⟩))

private lemma layer_len (hx : x ∈ small G) (h : r ∈ layer G x) :
    6 ≤ r.card ∧ r.card = 3 * M G x r := by
  obtain ⟨hr,big,a⟩ := lh G h
  have lt := long G hr big
  have e := (one_way G hr (cyc G hx) (by rwa [len G hx]) a).2
  rw [len G hx] at e
  omega

private lemma layer_mass (hx : x ∈ small G) :
    (∑ r ∈ layer G x, r.card) + 3 * k G x = 36 := by
  have sum := sum_sdiff (f := M G x) (show small G ⊆ cycles G from filter_subset _ _)
  rw [Q11.row_sum G (cyc G hx)] at sum
  have e : ∑ r ∈ layer G x, r.card = 3 * ∑ r ∈ cycles G \ small G, M G x r := by
    rw [mul_sum, layer, sum_filter]
    refine sum_congr rfl fun r hr => ?_
    split
    · rename_i h
      exact (layer_len G hx (mem_filter.mpr ⟨hr,h⟩)).2
    rename_i h
    rw [(canonical G (mem_sdiff.mp hr).1 (cyc G hx)).mp (not_ne_iff.mp h), mul_zero]
  unfold k
  omega

private lemma layer_min (hx : x ∈ small G) (h : r ∈ layer G x)
    (hs : s ∈ cycles G) (bs : s ∉ small G) (dv : 3 ∣ s.card) (adj : M G r s ≠ 0) :
    r.card ≤ s.card := by
  obtain ⟨hr,_,a⟩ := lh G h
  obtain ⟨i,hi⟩ := Q11.inhabited G hr
  obtain ⟨j,hj,jx⟩ := neighbor G hr (cyc G hx) hi a
  obtain ⟨l,hl,ls⟩ := neighbor G hr hs hi adj
  by_contra! lt
  have e := unique_shorter G hr hi (card_pos.mpr (Q11.inhabited G hs)) lt hj hl
    (by rwa [jx, len G hx]) (by rw [ls])
  exact bs (ls ▸ e ▸ jx.symm ▸ hx)

private lemma layer_eq (hx : x ∈ small G) (hy : y ∈ small G)
    (h : r ∈ layer G x) (g : s ∈ layer G y) (adj : M G r s ≠ 0) : r.card = s.card := by
  obtain ⟨hr,br,_⟩ := lh G h
  obtain ⟨hs,bs,_⟩ := lh G g
  exact le_antisymm (layer_min G hx h hs bs ⟨_,(layer_len G hy g).2⟩ adj)
    (layer_min G hy g hr br ⟨_,(layer_len G hx h).2⟩ (nonzero G hr hs adj))

private lemma layer_row (hx : x ∈ small G) (hr : r ∈ cycles G) (br : r ∉ small G) :
    (∑ s ∈ layer G x, M G r s) + (∑ y ∈ small G, M G r y * M G y x) = 3 := by
  have e := Q11.two_steps G hr (cyc G hx)
  rw [if_neg (show r ≠ x from fun h => br (h.symm ▸ hx)), len G hx,
    ← sum_sdiff (show small G ⊆ cycles G from filter_subset _ _)] at e
  rw [layer, sum_filter]
  refine Eq.trans (congrArg (· + ∑ y ∈ small G, M G r y * M G y x) ?_) e
  refine sum_congr rfl fun s hs => ?_
  have := binary G (mem_sdiff.mp hs).1 hx
  split
  · rw [show M G s x = 1 by omega, mul_one]
  rw [show M G s x = 0 by omega, mul_zero]

private lemma other_zero (h : r ∈ layer G x) (hx : x ∈ small G) (hy : y ∈ small G)
    (ne : y ≠ x) : M G r y = 0 := by
  obtain ⟨hr,br,a⟩ := lh G h
  have le : M G r y + M G r x ≤ k G r := by
    rw [← sum_pair (f := M G r) ne]
    exact sum_le_sum_of_subset (insert_subset hy (singleton_subset_iff.mpr hx))
  have := outside G hr br
  omega

private lemma internal (hx : x ∈ small G) (h : r ∈ layer G x) :
    ∑ s ∈ layer G x, M G r s = 3 := by
  obtain ⟨hr,br,_⟩ := lh G h
  have e := layer_row G hx hr br
  rw [sum_eq_single_of_mem x hx (fun y hy ne => by rw [other_zero G h hx hy ne, zero_mul]),
      Q11.diagonal_empty G (cyc G hx), mul_zero, add_zero] at e
  exact e

-- Only repeated neighbors within a block contribute to this excess.
private lemma excess (hr : r ∈ cycles G) :
    (∑ s ∈ cycles G, M G r s * (M G s r - 1)) + 3 = r.card := by
  have e := Q11.two_steps G hr hr
  rw [if_pos rfl, mul_one] at e
  have h : (∑ s ∈ cycles G, M G r s * (M G s r - 1)) + 12 = 9 + r.card := by
    rw [← Q11.row_sum G hr, ← sum_add_distrib, ← e]
    apply sum_congr rfl
    intro s hs
    by_cases a : M G r s = 0
    · simp [a]
    have := nonzero G hr hs a
    rw [← Nat.mul_succ, show (M G s r - 1).succ = M G s r by omega]
  omega

private lemma block_bound (hr : r ∈ cycles G) (hs : s ∈ cycles G) :
    M G r s * (M G s r - 1) + 3 ≤ r.card := by
  have e := excess G hr
  exact le_trans (Nat.add_le_add_right
    (single_le_sum (f := fun u => M G r u * (M G u r - 1)) (fun _ _ => Nat.zero_le _) hs) 3) e.le

private lemma mass_floor (hx : x ∈ small G) (h : r ∈ layer G x) :
    18 ≤ (∑ t ∈ layer G x with t.card = r.card, t.card) ∧
    ((∑ t ∈ layer G x with t.card = r.card, t.card) = 18 → r.card = 6) := by
  let B := (layer G x).filter fun t => t.card = r.card
  have hr : r ∈ B := mem_filter.mpr ⟨h,rfl⟩
  have eq : ∑ t ∈ B, M G r t = 3 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) (internal G hx h)
    intro s hs miss
    by_contra a
    exact miss (mem_filter.mpr ⟨hs,(layer_eq G hx hx h hs a).symm⟩)
  have size := (layer_len G hx h).1
  have m := (lh G h).1
  rw [← sum_erase_add _ _ hr, Q11.diagonal_empty G m, add_zero] at eq
  obtain ⟨s,hs,a⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ s ∈ B.erase r, M G r s ≠ 0 by omega)
  change 18 ≤ (∑ t ∈ B, t.card) ∧ ((∑ t ∈ B, t.card) = 18 → r.card = 6)
  rw [sum_const_nat (m := r.card) (fun t ht => (mem_filter.mp ht).2)]
  change 18 ≤ B.card * r.card ∧ (B.card * r.card = 18 → r.card = 6)
  have p := card_pos.mpr (show (B.erase r).Nonempty from ⟨s,hs⟩)
  rw [card_erase_of_mem hr] at p
  by_cases b : B.card ≥ 3
  · have := Nat.mul_le_mul_right r.card b
    omega
  have single : B.erase r = {s} := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hs) (by rw [card_erase_of_mem hr, card_singleton]; omega) |>.symm
  rw [single, sum_singleton] at eq
  obtain ⟨g,e⟩ := mem_filter.mp (mem_erase.mp hs).2
  have n := (lh G g).1
  have sx : s ≠ x := fun z => (lh G g).2.1 (z.symm ▸ hx)
  have bound := sum_le_sum_of_subset (f := fun u => M G r u * (M G u r - 1))
    (insert_subset n (singleton_subset_iff.mpr (cyc G hx)))
  have one := (one_way G m (cyc G hx) (by rw [len G hx]; omega) (lh G h).2.2).1
  rw [sum_pair sx, eq_sym G n m e, eq, one] at bound
  have := excess G m
  have d := (layer_len G hx h).2
  have lo := Nat.mul_le_mul_right r.card (show 2 ≤ B.card by omega)
  omega

private lemma uniform_layer (hx : x ∈ small G) (h : r ∈ layer G x) (g : s ∈ layer G x) :
    r.card = s.card := by
  by_contra ne
  let B (a : C) := (layer G x).filter fun t => t.card = a.card
  have dis : Disjoint (B r) (B s) := disjoint_left.mpr fun _ hr hs =>
    ne ((mem_filter.mp hr).2.symm.trans (mem_filter.mp hs).2)
  have le := sum_le_sum_of_subset (f := Finset.card)
    (show B r ∪ B s ⊆ layer G x from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [sum_union dis] at le
  have mr := mass_floor G hx h
  have ms := mass_floor G hx g
  have total := layer_mass G hx
  change (∑ t ∈ layer G x with t.card = r.card, t.card) +
    (∑ t ∈ layer G x with t.card = s.card, t.card) ≤ ∑ t ∈ layer G x, t.card at le
  omega

private lemma parity_row (hr : r ∈ cycles G)
    (h : ∀ s ∈ cycles G, M G r s ≠ 0 → r.card = s.card) : Odd r.card := by
  have e := excess G hr
  have even : Even (∑ s ∈ cycles G, M G r s * (M G s r - 1)) := by
    refine Finset.even_sum _ fun s hs => ?_
    by_cases z : M G r s = 0
    · simp [z]
    rw [eq_sym G hs hr (h s hs z).symm, Nat.even_mul, Nat.even_iff, Nat.even_iff]
    omega
  obtain ⟨n,hn⟩ := even
  exact ⟨n+1,by omega⟩

private lemma not_four (hr : r ∈ cycles G) : r.card ≠ 4 := by
  intro four
  have e := excess G hr
  obtain ⟨s,hs,a⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ s ∈ cycles G, M G r s * (M G s r - 1)) ≠ 0 by omega)
  have eq : M G r s * (M G s r - 1) = 1 := by have := block_bound G hr hs; omega
  have one := Nat.eq_one_of_dvd_one (show M G r s ∣ 1 from ⟨_,eq.symm⟩)
  rw [one, one_mul] at eq
  have h := Q11.balance G hr hs
  rw [one, show M G s r = 2 by omega] at h
  have := (size_bounds G hs).1
  omega

private lemma layer_divisor (hx : x ∈ small G) (h : r ∈ layer G x) :
    (layer G x).card * r.card + 3 * k G x = 36 := by
  have e := layer_mass G hx
  rw [sum_const_nat (m := r.card) (fun s g => uniform_layer G hx g h)] at e
  exact e

private lemma layer_choices (hx : x ∈ small G) (h : r ∈ layer G x) (zero : k G x = 0) :
    r.card = 6 ∨ r.card = 9 ∨ r.card = 12 ∨ r.card = 18 := by
  have e := layer_divisor G hx h
  rw [zero, mul_zero, add_zero] at e
  have d : r.card ∣ 36 := ⟨_, e.symm.trans (mul_comm _ _)⟩
  have l := (layer_len G hx h).1
  have u := (size_bounds G (lh G h).1).2
  interval_cases r.card <;> omega

private lemma unlinked (hx : x ∈ small G) (h : r ∈ layer G x) (zero : k G x = 0)
    (hs : s ∈ cycles G) (bs : s ∉ small G) (row : ∑ t ∈ layer G x, M G s t = 3) :
    s.card = r.card := by
  have big := long G hs bs
  obtain ⟨t,ht,adj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ t ∈ layer G x, M G s t ≠ 0 by omega)
  have ct := (lh G ht).1
  have rt := uniform_layer G hx h ht
  have st : s.card = t.card := by
    rcases lt_trichotomy s.card t.card with lt|eq|lt
    · have a := nonzero G hs ct adj
      have nd : ¬ 3 ∣ s.card := fun dv => lt.not_ge (layer_min G hx ht hs bs dv a)
      have mv := (one_way G ct hs lt a).2
      have b : M G s t ≤ 3 := (single_le_sum (f := M G s) (fun _ _ => Nat.zero_le _) ht).trans row.le
      have c := layer_choices G hx ht zero
      have nf := not_four G hs
      interval_cases M G s t <;> omega
    · exact eq
    obtain ⟨i,hi⟩ := Q11.inhabited G hs
    obtain ⟨j,hj,jt⟩ := neighbor G hs ct hi adj
    rw [← sum_erase_add _ _ ht,(one_way G hs ct lt adj).1] at row
    obtain ⟨u,hu,au⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ u ∈ (layer G x).erase t, M G s u ≠ 0 by omega)
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    obtain ⟨l,hl,lu⟩ := neighbor G hs (lh G hu).1 hi au
    have e := unique_shorter G hs hi (card_pos.mpr (Q11.inhabited G ct)) lt hj hl
      (by rw [jt]) (by rw [lu,uniform_layer G hx hu ht])
    exact (ne (lu.symm.trans (e ▸ jt))).elim
  exact st.trans rt.symm

private lemma long_mass :
    (∑ r ∈ cycles G \ small G, r.card) + (small G).card * 3 = 135 := by
  rw [← sum_const_nat (s := small G) (f := Finset.card) (fun _ h => len G h),
    sum_sdiff (show small G ⊆ cycles G from filter_subset _ _)]
  exact (q11_defect_cycle_lengths G).1

private lemma one_impossible (one : (small G).card = 1) (zero : ∀ x ∈ small G, k G x = 0) :
    False := by
  obtain ⟨x,xe⟩ := card_eq_one.mp one
  have hx : x ∈ small G := by simp [xe]
  have mass := layer_mass G hx
  rw [zero x hx, mul_zero, add_zero] at mass
  obtain ⟨r,h,_⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ t ∈ layer G x, t.card) ≠ 0 by omega)
  have size (s) (hs : s ∈ cycles G \ small G) : s.card = r.card := by
    obtain ⟨c,b⟩ := mem_sdiff.mp hs
    have row := layer_row G hx c b
    rw [xe, sum_singleton, Q11.diagonal_empty G (cyc G hx), mul_zero, add_zero] at row
    exact unlinked G hx h (zero x hx) c b row
  have total := long_mass G
  rw [sum_const_nat size, one] at total
  have six : r.card = 6 ∨ r.card = 12 := by
    rcases layer_choices G hx h (zero x hx) with a|a|a|a <;> rw [a] at total <;> omega
  have miss : ∃ t ∈ cycles G \ small G, t ∉ layer G x := by
    by_contra! no
    have eq : layer G x = cycles G \ small G := Subset.antisymm (filter_subset _ _) no
    rw [eq, sum_const_nat size] at mass
    omega
  obtain ⟨t,ht,m⟩ := miss
  obtain ⟨n,hn⟩ := parity_row G (mem_sdiff.mp ht).1 (fun s hs adj => by
    have big : s ∉ small G := by
      intro g
      rw [xe, mem_singleton] at g
      subst s
      exact m (mem_filter.mpr ⟨ht,adj⟩)
    exact (size t ht).trans (size s (mem_sdiff.mpr ⟨hs,big⟩)).symm)
  rw [size t ht] at hn
  omega

private lemma all_linked (five : (small G).card = 5) (four : ∀ x ∈ small G, k G x = 4)
    (hr : r ∈ cycles G) (br : r ∉ small G) : ∃ x ∈ small G, r ∈ layer G x := by
  have each (x) (hx : x ∈ small G) : ∑ t ∈ cycles G \ small G, t.card * M G t x = 24 := by
    have e := layer_mass G hx
    rw [layer, sum_filter, four x hx] at e
    refine Eq.trans (sum_congr rfl ?_) (show (∑ t ∈ cycles G \ small G,
      if M G t x ≠ 0 then t.card else 0) = 24 by omega)
    intro t ht
    have := binary G (mem_sdiff.mp ht).1 hx
    split
    · rw [show M G t x = 1 by omega, mul_one]
    rw [show M G t x = 0 by omega, mul_zero]
  have eq : ∑ t ∈ cycles G \ small G, t.card * k G t = ∑ t ∈ cycles G \ small G, t.card := by
    have h := long_mass G
    rw [five] at h
    simp only [k, mul_sum]
    rw [sum_comm, sum_const_nat each, five]
    omega
  have e := (sum_eq_sum_iff_of_le (fun t ht =>
    mul_le_of_le_one_right (Nat.zero_le t.card) (outside G (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2))).mp
      eq r (mem_sdiff.mpr ⟨hr,br⟩)
  have pos := (size_bounds G hr).1
  have nz : k G r ≠ 0 := by intro z; rw [z,mul_zero] at e; omega
  obtain ⟨x,hx,a⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨x,hx,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hr,br⟩,a⟩⟩

private lemma five_lengths (five : (small G).card = 5) (four : ∀ x ∈ small G, k G x = 4)
    (hr : r ∈ cycles G) (br : r ∉ small G) :
    (r.card = 6 ∨ r.card = 12) ∧ ∀ s ∈ cycles G, s ∉ small G → s.card = r.card := by
  obtain ⟨x,hx,h⟩ := all_linked G five four hr br
  constructor
  · have eq := layer_divisor G hx h
    rw [four x hx] at eq
    have size := layer_len G hx h
    have bound := (size_bounds G hr).2
    have pos : 2 ≤ (layer G x).card := by
      have m := internal G hx h
      rw [← sum_erase_add _ _ h, Q11.diagonal_empty G hr, add_zero] at m
      obtain ⟨t,ht,_⟩ := exists_ne_zero_of_sum_ne_zero
        (show ∑ t ∈ (layer G x).erase r, M G r t ≠ 0 by omega)
      have := card_pos.mpr (show ((layer G x).erase r).Nonempty from ⟨t,ht⟩)
      rw [card_erase_of_mem h] at this
      omega
    interval_cases r.card <;> omega
  intro s hs bs
  obtain ⟨y,hy,g⟩ := all_linked G five four hs bs
  have e := layer_row G hx hs bs
  have b : (∑ z ∈ small G, M G s z * M G z x) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (outside G hs bs)
    exact fun z hz => mul_le_of_le_one_right (Nat.zero_le _) (binary G (cyc G hz) hx)
  obtain ⟨t,ht,adj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ t ∈ layer G x, M G s t ≠ 0 by omega)
  exact (layer_eq G hy hx g ht adj).trans (uniform_layer G hx ht h)

end Q11

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111) {r s t x : C}

private lemma common {i j : V} (ne : i ≠ j) (ok : j ∉ (frame G).D i) :
    ∃ z ∈ G.red i, z ∈ G.red j := by
  have p : 0 < (G.red j ∩ G.red i).card :=
    Nat.pos_of_ne_zero (fun e => ok ((frame G).memD.mpr ⟨ne.symm,e⟩))
  obtain ⟨z,hz⟩ := card_pos.mp p
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

private lemma multiple (hr : r ∈ cycles G) (ht : t ∈ cycles G)
    {i j z : V} (hi : i ∈ r) (hj : j ∈ r) (ne : i ≠ j)
    (hz : z ∈ t) (iz : z ∈ G.red i) (jz : z ∈ G.red j) : 2 ≤ M G t r := by
  rw [← Q11.uniform G ht hr hz]
  by_contra! h
  exact ne (card_le_one.mp (by omega : (G.red z ∩ r).card ≤ 1) i
    (mem_inter.mpr ⟨G.symm.mp iz,hi⟩) j (mem_inter.mpr ⟨G.symm.mp jz,hj⟩))

private lemma heavy (hx : x ∈ small G) (h : r ∈ layer G x) (g : s ∈ layer G x)
    (sz : r.card = 12) (adj : M G r s = 3)
    (ht : t ∈ cycles G) (big : t.card = 12) (two : 2 ≤ M G r t) : t = s := by
  by_contra ne
  obtain ⟨hr,_,rx⟩ := lh G h
  obtain ⟨hs,bs,_⟩ := lh G g
  have tx : t ≠ x := fun e => by rw [e,len G hx] at big; omega
  have sx : s ≠ x := fun e => bs (e.symm ▸ hx)
  have ex := excess G hr
  have b := sum_le_sum_of_subset (f := fun u => M G r u * (M G u r - 1))
    (insert_subset ht (insert_subset hs (singleton_subset_iff.mpr (cyc G hx))))
  have one := (one_way G hr (cyc G hx) (by rw [sz,len G hx]; decide) rx).1
  have d := (layer_len G hx h).2
  rw [sum_insert (by simp [ne,tx]), sum_pair sx, one,
    eq_sym G ht hr (big.trans sz.symm), eq_sym G hs hr (uniform_layer G hx g h),adj] at b
  have lo := Nat.mul_le_mul two (show 1 ≤ M G r t - 1 by omega)
  omega

private lemma partner {j : V} (hj : j ∈ s) (hs : s ∈ cycles G) (sz : s.card = 12) :
    ∃ p, (frame G).D p ⊆ G.red j ∧ cycle G p ∉ small G ∧ 2 ≤ M G s (cycle G p) := by
  have e := match_count G j
  rw [(Q11.fiber G hs j).mp hj, sz, if_neg (by decide : (12 : ℕ) ≠ 3)] at e
  obtain ⟨p,hp⟩ := card_pos.mp (e.symm ▸ (by decide : 0 < 1) :
    0 < #{p | (frame G).D j ⊆ G.red p})
  have sub := (match_symm G j p).mp (mem_filter.mp hp).2
  refine ⟨p,sub,?_,?_⟩
  · intro sm
    have m := match_count G p
    rw [len G sm, if_pos rfl] at m
    exact (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,sub⟩⟩).ne' m
  rw [← Q11.uniform G hs (Q11.cycle_mem G p) hj, ← (frame G).two_missing p]
  exact card_le_card (subset_inter sub (fun _ z => dmem G z))

private lemma no_twelve (five : (small G).card = 5) (four : ∀ x ∈ small G, k G x = 4)
    (hr : r ∈ cycles G) (br : r ∉ small G) (sz : r.card = 12) : False := by
  obtain ⟨x,hx,h⟩ := all_linked G five four hr br
  have all (t) (ht : t ∈ cycles G) (bt : t ∉ small G) : t.card = 12 :=
    ((five_lengths G five four hr br).2 t ht bt).trans sz
  have count := layer_divisor G hx h
  rw [four x hx,sz] at count
  obtain ⟨s,se⟩ := card_eq_one.mp (show ((layer G x).erase r).card = 1 by
    rw [card_erase_of_mem h]; omega)
  have g : s ∈ layer G x := (mem_erase.mp (show s ∈ (layer G x).erase r by simp [se])).2
  have hs := (lh G g).1
  have ss := all s hs (lh G g).2.1
  have adj := internal G hx h
  rw [← sum_erase_add _ _ h, se, sum_singleton, Q11.diagonal_empty G hr, add_zero] at adj
  have back := (eq_sym G hs hr (ss.trans sz.symm)).trans adj
  obtain ⟨i,hi⟩ := Q11.inhabited G hr
  obtain ⟨w⟩ := tour G hr hi
  let v := w.v
  have mem (n : ℕ) : v n ∈ r := by
    rw [Q11.fiber G hr]
    induction n with
    | zero => rw [show v 0 = i from w.start]; exact (Q11.fiber G hr i).mp hi
    | succ n ih => exact (Q11.step G (w.edge n)).trans ih
  have inj {a b : ℕ} (ha : a < 12) (hb : b < 12) (ne : a ≠ b) : v a ≠ v b :=
    fun e => ne (w.unique a b (by omega) (by omega) e)
  have pair (n) : (frame G).D (v (n+1)) = {v n,v (n+2)} :=
    corner G ((frame G).symD.mp (w.edge n)) (w.edge (n+1)) (w.turn n)
  have three (n : ℕ) {z : V} (zs : z ∈ short G) (e : z ∈ G.red (v n)) :
      z ∈ G.red (v (n+3)) := repeats G (w.edge n) (w.edge (n+1)) (w.edge (n+2))
        (w.turn n) (w.turn (n+1)) zs e
  have two6 : v 2 ≠ v 6 := inj (by decide) (by decide) (by decide)
  obtain ⟨j,a,b⟩ := common G two6 (by
    rw [pair 1, mem_insert, mem_singleton]
    exact not_or.mpr ⟨inj (by decide) (by decide) (by decide), inj (by decide) (by decide) (by decide)⟩)
  have js : j ∉ short G := fun z => (frame G).no_common (w.edge 5) (three 2 z a) b
  have cj := Q11.cycle_mem G j
  have big := all _ cj (mt (short_iff G cj (Q11.self_mem G j)).mpr js)
  have two := multiple G hr cj (mem 2) (mem 6) two6 (Q11.self_mem G j) a b
  rw [eq_sym G cj hr (big.trans sz.symm)] at two
  have jmem := (Q11.fiber G hs j).mpr (heavy G hx h g sz adj cj big two)
  have apart (n : ℕ) (lt : n+6 < 12) (e : j ∈ G.red (v n)) (f : j ∈ G.red (v (n+6))) :
      False := by
    obtain ⟨z,hz,zx⟩ := neighbor G hr (cyc G hx) (mem n) (lh G h).2.2
    have zs := (isShort G).mpr (by rw [zx,len G hx])
    have ne := inj (show n < 12 by omega) lt (by omega)
    have eq := card_le_one.mp (G.c4 ne) j (mem_inter.mpr ⟨e,f⟩) z
      (mem_inter.mpr ⟨hz,three (n+3) zs (three n zs hz)⟩)
    exact js (eq.symm ▸ zs)
  have no4 : v 4 ∉ G.red j := by
    intro m
    have l : (frame G).D (v 3) ⊆ G.red j := by
      rw [pair 2]; exact insert_subset (G.symm.mp a) (singleton_subset_iff.mpr m)
    have u : (frame G).D (v 5) ⊆ G.red j := by
      rw [pair 4]; exact insert_subset m (singleton_subset_iff.mpr (G.symm.mp b))
    have z := card_le_card (subset_inter ((match_symm G _ _).mp l) ((match_symm G _ _).mp u))
    have le := z.trans (G.c4 (inj (by decide) (by decide) (by decide)))
    rw [(frame G).two_missing] at le
    omega
  obtain ⟨p,sub,bp,d⟩ := partner G jmem hs ss
  have pr := heavy G hx g h ss back (Q11.cycle_mem G p) (all _ (Q11.cycle_mem G p) bp) d
  have inc : (frame G).D p ⊆ G.red j ∩ r :=
    subset_inter sub (fun _ e => by rw [← pr]; exact dmem G e)
  have hit : v 2 ∈ (frame G).D p ∨ v 6 ∈ (frame G).D p := by
    by_contra! z
    have le := card_le_card (show insert (v 2) (insert (v 6) ((frame G).D p)) ⊆ G.red j ∩ r from
      insert_subset (mem_inter.mpr ⟨G.symm.mp a,mem 2⟩)
        (insert_subset (mem_inter.mpr ⟨G.symm.mp b,mem 6⟩) inc))
    rw [card_insert_of_notMem (by simp [two6,z.1]),card_insert_of_notMem z.2,
      (frame G).two_missing,Q11.uniform G hs hr jmem,back] at le
    omega
  rw [(frame G).symD, (frame G).symD (x := p) (z := v 6), pair 1, pair 5,
    mem_insert, mem_singleton, mem_insert, mem_singleton] at hit
  rcases hit with (rfl|rfl)|(rfl|rfl)
  · rw [pair 0] at sub
    exact apart 0 (by decide) (G.symm.mp (sub (by simp))) b
  · rw [pair 2] at sub
    exact no4 (sub (by simp))
  · rw [pair 4] at sub
    exact no4 (sub (by simp))
  rw [pair 6] at sub
  exact apart 2 (by decide) a (G.symm.mp (sub (by simp)))

private lemma mixed (five : (small G).card = 5) (four : ∀ x ∈ small G, k G x = 4)
    (hr : r ∈ cycles G) (br : r ∉ small G) : r.card = 6 :=
  ((five_lengths G five four hr br).1).resolve_right (no_twelve G five four hr br)

private lemma full (many : (small G).card = 45) : cycles G = small G := by
  have mass := long_mass G
  rw [many] at mass
  refine Subset.antisymm (fun r hr => ?_) (filter_subset _ _)
  by_contra b
  have h := single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨hr,b⟩)
  have := (size_bounds G hr).1
  omega

private lemma options : ((small G).card = 5 ∧ ∀ x ∈ small G, k G x = 4) ∨
    (small G).card = 45 := by
  rcases q11_defect_triangle_parameters G with ⟨one,z⟩|h|h
  · exact (one_impossible G one z).elim
  · exact Or.inl h
  exact Or.inr h.1

end Q11

/-- Only two length multisets survive, with 45 or 25 components. -/
theorem q11_defect_cycle_classification (G : C4BookGraph 135 111) :
    ((cycles G).card = 45 ∧ ∀ r ∈ cycles G, r.card = 3) ∨
    ((cycles G).card = 25 ∧ (small G).card = 5 ∧ (cycles G \ small G).card = 20 ∧
      ∀ r ∈ cycles G \ small G, r.card = 6) := by
  rcases options G with ⟨five,four⟩|many
  · right
    have eq (r) (h : r ∈ cycles G \ small G) :=
      mixed G five four (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have mass := long_mass G
    rw [sum_const_nat eq, five] at mass
    have count := card_sdiff_of_subset (show small G ⊆ cycles G from filter_subset _ _)
    exact ⟨by omega,five,by omega,eq⟩
  left
  rw [full G many]
  exact ⟨many,fun _ h => len G h⟩

theorem q11_even_cycle_count_even (G : C4BookGraph 135 111) :
    #{r ∈ cycles G | Even r.card} = 0 ∨ #{r ∈ cycles G | Even r.card} = 20 := by
  rcases q11_defect_cycle_classification G with ⟨_,h⟩|⟨_,_,n,h⟩
  · left
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun r hr => by
      obtain ⟨c,e⟩ := mem_filter.mp hr
      rw [h r c, Nat.even_iff] at e
      omega)
  right
  refine Eq.trans (congrArg Finset.card ?_) n
  ext r
  rw [mem_filter, mem_sdiff]
  constructor
  · rintro ⟨c,e⟩
    refine ⟨c,fun a => ?_⟩
    rw [len G a, Nat.even_iff] at e
    omega
  exact fun a => ⟨a.1,by rw [h r (mem_sdiff.mpr a),Nat.even_iff]⟩

theorem q11_no_five_or_seven_cycles (G : C4BookGraph 135 111) :
    (cycles G).card ≠ 5 ∧ (cycles G).card ≠ 7 := by
  rcases q11_defect_cycle_classification G with h|h <;> omega

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111) {r s : C}

/-- The endpoints of two defect steps from a vertex. -/
def cell (i : V) := ((frame G).D i).biUnion (frame G).D

def cells := univ.image (cell G)

/-- One defect step exchanges the two halves of a hexagon and fixes a triangle. -/
def mate (r : C) := r.biUnion (frame G).D

private lemma either_size (hr : r ∈ cycles G) : r.card = 3 ∨ r.card = 6 := by
  rcases q11_defect_cycle_classification G with ⟨_,h⟩|⟨_,_,_,h⟩
  · exact Or.inl (h r hr)
  by_cases a : r ∈ small G
  · exact Or.inl (len G a)
  exact Or.inr (h r (mem_sdiff.mpr ⟨hr,a⟩))

-- Traverse six edges, making two turns around a triangular component.
private lemma six (i : V) :
    ∃ a b c d e : V, (frame G).D i = {a,e} ∧ (frame G).D a = {i,b} ∧
      (frame G).D b = {a,c} ∧ (frame G).D c = {b,d} ∧
      (frame G).D d = {c,e} ∧ (frame G).D e = {d,i} ∧
      i ≠ b ∧ i ≠ d ∧ b ≠ d ∧ a ≠ e := by
  obtain ⟨w⟩ := tour G (Q11.cycle_mem G i) (Q11.self_mem G i)
  have p : Function.Periodic w.v 6 := by
    rcases either_size G (Q11.cycle_mem G i) with h|h
    · have a := w.period.nat_mul 2
      rw [h] at a
      exact a
    exact h ▸ w.period
  have z : w.v 6 = i := by simpa only [zero_add,w.start] using p 0
  have t (n) := corner G ((frame G).symD.mp (w.edge n)) (w.edge (n+1)) (w.turn n)
  have ae : w.v 1 ≠ w.v 5 := by
    have e := w.turn 5
    rw [show 5+2 = 1+6 from rfl, p] at e
    exact e.symm
  have f : (frame G).D i = {w.v 1,w.v 5} := by
    apply corner G _ _ ae
    · simpa only [w.start] using w.edge 0
    simpa only [z] using (frame G).symD.mp (w.edge 5)
  refine ⟨w.v 1,w.v 2,w.v 3,w.v 4,w.v 5,f,?_,t 1,t 2,t 3,?_,?_,?_,w.turn 2,ae⟩
  · simpa only [w.start] using t 0
  · have u : (frame G).D (w.v 5) = {w.v 4,w.v 6} := t 4
    rwa [z] at u
  · simpa only [w.start] using w.turn 0
  have u : w.v 6 ≠ w.v 4 := (w.turn 4).symm
  rwa [z] at u

private lemma cell_info (i : V) :
    (cell G i).card = 3 ∧ i ∈ cell G i ∧
    (∀ j ∈ cell G i, cell G j = cell G i) ∧
    (∀ j ∈ (frame G).D i, mate G (cell G i) = cell G j) := by
  obtain ⟨a,b,c,d,e,f,fa,fb,fc,fd,fe,ib,id',bd,_⟩ := six G i
  have ci : cell G i = {i,b,d} := by
    ext x
    simp only [cell, f, biUnion_insert, singleton_biUnion, fa, fe, mem_union, mem_insert, mem_singleton]
    tauto
  rw [ci]
  refine ⟨card_eq_three.mpr ⟨_,_,_,ib,id',bd,rfl⟩,by simp,?_,?_⟩
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact ci
    · ext x
      simp only [cell,fb,biUnion_insert,singleton_biUnion,fa,fc,mem_union,mem_insert,mem_singleton]
      tauto
    ext x
    simp only [cell,fd,biUnion_insert,singleton_biUnion,fc,fe,mem_union,mem_insert,mem_singleton]
    tauto
  intro j hj
  rw [f,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · ext x
    simp only [mate,cell,fa,biUnion_insert,singleton_biUnion,f,fb,fd,mem_union,mem_insert,mem_singleton]
    tauto
  ext x
  simp only [mate,cell,fe,biUnion_insert,singleton_biUnion,f,fb,fd,mem_union,mem_insert,mem_singleton]
  tauto

private lemma cell_mem (i : V) : cell G i ∈ cells G := mem_image_of_mem _ (mem_univ i)
private lemma here (i : V) : i ∈ cell G i := (cell_info G i).2.1
private lemma three (hr : r ∈ cells G) : r.card = 3 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact (cell_info G i).1

private lemma part (hr : r ∈ cells G) (i : V) : i ∈ r ↔ cell G i = r := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  exact ⟨(cell_info G j).2.2.1 i, fun e => e ▸ here G i⟩

private lemma cell_sub (i : V) : cell G i ⊆ cycle G i := by
  intro j hj
  obtain ⟨a,ha,aj⟩ := mem_biUnion.mp hj
  rw [← Q11.step G ha]
  exact dmem G aj

private lemma mate_at {i j : V} (ij : j ∈ (frame G).D i) :
    mate G (cell G i) = cell G j := (cell_info G i).2.2.2 j ij

private lemma mate_info (hr : r ∈ cells G) :
    mate G r ∈ cells G ∧ mate G (mate G r) = r := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((frame G).D i).card by rw [(frame G).two_missing]; decide)
  rw [mate_at G hj, mate_at G ((frame G).symD.mp hj)]
  exact ⟨cell_mem G _,rfl⟩

private lemma fixed : (cells G).filter (fun r => mate G r = r) = small G := by
  ext r
  rw [mem_filter]
  constructor
  · rintro ⟨hr,f⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    have sub : cycle G i ⊆ cell G i := by
      intro j hj
      have path := (Q11.reachable G).mp hj
      clear hj
      induction path with
      | refl => exact here G i
      | @tail a b _ e ih =>
        rw [← f]
        exact mem_biUnion.mpr ⟨a,ih,e⟩
    have eq := Subset.antisymm (cell_sub G i) sub
    exact mem_filter.mpr ⟨eq.symm ▸ Q11.cycle_mem G i,three G hr⟩
  intro hr
  obtain ⟨i,_,eq⟩ := mem_image.mp (cyc G hr)
  have size := len G hr
  subst r
  have e := eq_of_subset_of_card_le (cell_sub G i) (by rw [size,(cell_info G i).1])
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((frame G).D i).card by rw [(frame G).two_missing]; decide)
  have cj := eq_of_subset_of_card_le (cell_sub G j) (by rw [Q11.step G hj,size,(cell_info G j).1])
  rw [← e,mate_at G hj,cj,Q11.step G hj]
  exact ⟨cell_mem G i,e.symm⟩

private lemma cell_sum (S : C) (f : V → ℕ) :
    ∑ i ∈ S, f i = ∑ r ∈ cells G, ∑ i ∈ S ∩ r, f i := by
  rw [← sum_fiberwise_of_maps_to (s := S) (fun i _ => cell_mem G i) f]
  refine sum_congr rfl fun r hr => ?_
  congr 1
  ext i
  rw [mem_filter,mem_inter,part G hr]

private lemma count_cells : (cells G).card = 45 := by
  have e := cell_sum G univ (fun _ => 1)
  simp only [univ_inter, sum_const, smul_eq_mul, mul_one, card_univ,Fintype.card_fin] at e
  rw [sum_const_nat (fun _ h => three G h)] at e
  omega

private lemma second_defect (i j : V) :
    (∑ z ∈ (frame G).D i, ((frame G).D z ∩ G.red j).card) =
      (G.red j ∩ cell G i).card + if i ∈ G.red j then 1 else 0 := by
  obtain ⟨a,b,c,d,e,f,fa,_,_,_,fe,ib,id',bd,ae⟩ := six G i
  have ci : cell G i = {i,b,d} := by
    ext x
    simp only [cell, f, biUnion_insert, singleton_biUnion, fa, fe, mem_union, mem_insert, mem_singleton]
    tauto
  rw [ci,f,sum_pair ae,fa,fe,inter_comm (G.red j)]
  simp only [← filter_mem_eq_inter,card_filter,sum_pair ib,sum_pair id'.symm,
    sum_insert (show i ∉ ({b,d} : C) by simp [ib,id']),sum_pair bd]
  omega

private lemma cell_swap (i j : V) : (G.red j ∩ cell G i).card = (G.red i ∩ cell G j).card := by
  have e (x y : V) :
      (G.red y ∩ cell G x).card + (if x ∈ G.red y then 1 else 0) =
        ∑ z ∈ (frame G).D x, (G.red z ∩ (frame G).D y).card := by
    rw [← second_defect]
    exact sum_congr rfl fun z _ => by rw [transfer,inter_comm]
  have h := e i j
  rw [G.exchange,← e, if_congr G.symm rfl rfl] at h
  exact Nat.add_right_cancel h

private lemma exists_cell (hr : r ∈ cells G) : r.Nonempty :=
  card_pos.mp (by rw [three G hr]; decide)

private lemma cell_uniform (hr : r ∈ cells G) (hs : s ∈ cells G) {i : V} (hi : i ∈ r) :
    (G.red i ∩ s).card = M G r s := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hs
  have w := exists_cell G hr
  rw [M,dif_pos w,cell_swap,cell_swap G j w.choose,(part G hr i).mp hi,
    (part G hr _).mp w.choose_spec]

private lemma cell_sym (hr : r ∈ cells G) (hs : s ∈ cells G) : M G r s = M G s r := by
  obtain ⟨i,hi⟩ := exists_cell G hr
  obtain ⟨j,hj⟩ := exists_cell G hs
  rw [← cell_uniform G hr hs hi,← cell_uniform G hs hr hj]
  simpa only [(part G hr i).mp hi,(part G hs j).mp hj] using cell_swap G j i

private lemma cell_row (hr : r ∈ cells G) : ∑ s ∈ cells G, M G r s = 12 := by
  obtain ⟨i,hi⟩ := exists_cell G hr
  have h := cell_sum G (G.red i) (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [sum_congr rfl (fun s hs => (cell_uniform G hr hs hi).symm),← h]
  exact (frame G).degree i

private lemma zero_cells (hr : r ∈ cells G) : M G r r = 0 ∧ M G r (mate G r) = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  have z (s : C) (hs : s ∈ cells G) (sub : s ⊆ cycle G i) : M G (cell G i) s = 0 := by
    rw [← cell_uniform G hr hs (here G i)]
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => ?_)
    exact q11_defect_cycles_independent G ((Q11.reachable G).mp (sub (mem_inter.mp hj).2))
      (mem_inter.mp hj).1
  refine ⟨z _ hr (cell_sub G i),z _ (mate_info G hr).1 ?_⟩
  intro j hj
  obtain ⟨a,ha,aj⟩ := mem_biUnion.mp hj
  rw [← (Q11.fiber G (Q11.cycle_mem G i) a).mp (cell_sub G i ha)]
  exact dmem G aj

private lemma cell_square (hr : r ∈ cells G) (hs : s ∈ cells G) :
    (∑ t ∈ cells G, M G r t * M G t s) + (if mate G r = s then 2 else 0) =
      3 + if r = s then 11 else 0 := by
  obtain ⟨i,hi⟩ := exists_cell G hr
  have h := (frame G).second i s
  change (∑ j ∈ G.red i, (G.red j ∩ s).card) + _ + _ = _ at h
  have per (t) (ht : t ∈ cells G) :
      ∑ j ∈ G.red i ∩ t, (G.red j ∩ s).card = M G r t * M G t s := by
    rw [sum_const_nat (fun j hj => cell_uniform G ht hs (mem_inter.mp hj).2),
      cell_uniform G hr ht hi]
  have d : ((frame G).D i ∩ s).card = if mate G r = s then 2 else 0 := by
    have e (j) (hj : j ∈ (frame G).D i) : j ∈ s ↔ mate G r = s := by
      rw [part G hs, ← mate_at G hj, (part G hr i).mp hi]
    split
    · rename_i eq
      rw [inter_eq_left.mpr (fun j hj => (e j hj).mpr eq),(frame G).two_missing]
    rename_i ne
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj =>
      ne ((e j (mem_inter.mp hj).1).mp (mem_inter.mp hj).2))
  rw [cell_sum G, sum_congr rfl per, d, three G hs, (frame G).degree] at h
  simp only [part G hs, (part G hr i).mp hi] at h
  split_ifs at * <;> omega

private lemma doubles (hr : r ∈ cells G) :
    (∀ s ∈ cells G, M G r s ≤ 2) ∧
    #{s ∈ cells G | M G r s = 2} = if mate G r = r then 0 else 1 := by
  have e := cell_square G hr hr
  rw [if_pos rfl] at e
  have sq : (∑ t ∈ cells G, M G r t * (M G r t - 1)) + 12 =
      ∑ t ∈ cells G, M G r t * M G t r := by
    rw [← cell_row G hr,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [cell_sym G ht hr]
    by_cases z : M G r t = 0
    · simp [z]
    rw [← Nat.mul_succ, show (M G r t - 1).succ = M G r t by omega]
  have le (s) (hs : s ∈ cells G) : M G r s ≤ 2 := by
    have b := single_le_sum (f := fun t => M G r t * (M G r t - 1)) (fun _ _ => Nat.zero_le _) hs
    by_contra! h
    have := Nat.mul_le_mul h (show 2 ≤ M G r s - 1 by omega)
    omega
  have f (t) (ht : t ∈ cells G) :
      M G r t * (M G r t - 1) = if M G r t = 2 then 2 else 0 := by
    have := le t ht
    interval_cases M G r t <;> decide
  rw [sum_congr rfl f, ← sum_filter, sum_const, smul_eq_mul] at sq
  refine ⟨le,?_⟩
  split_ifs at * <;> omega

end Q11

namespace Q11

local notation "V" => Fin 135
local notation "C" => Finset V
variable (G : C4BookGraph 135 111) {r s : C}

private lemma intertwine (hr : r ∈ cells G) (hs : s ∈ cells G) :
    M G (mate G r) s = M G r (mate G s) := by
  let cube (x y : C) := ∑ t ∈ cells G, (∑ u ∈ cells G, M G x u * M G u t) * M G t y
  have act (x y : C) (hx : x ∈ cells G) (hy : y ∈ cells G) :
      cube x y + 2 * M G (mate G x) y = 36 + 11 * M G x y := by
    have e (t) (ht : t ∈ cells G) :
        (∑ u ∈ cells G, M G x u * M G u t) * M G t y +
          (if mate G x = t then 2 * M G t y else 0) =
        3 * M G y t + (if x = t then 11 * M G t y else 0) := by
      have h := congrArg (· * M G t y) (cell_square G hx ht)
      rw [cell_sym G hy ht]
      simpa only [add_mul,ite_mul,zero_mul] using h
    have eq := sum_congr rfl e
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq_of_mem _ _ _ (mate_info G hx).1,
      sum_ite_eq_of_mem _ _ _ hx, ← mul_sum,cell_row G hy] at eq
    exact eq
  have symm : cube r s = cube s r := by
    simp only [cube,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
    rw [cell_sym G hr ht,cell_sym G ht hu,cell_sym G hu hs]
    ring
  have h := act r s hr hs
  have g := act s r hs hr
  rw [← symm,cell_sym G hs hr,cell_sym G (mate_info G hs).1 hr] at g
  omega

private lemma cell_binary (hr : r ∈ cells G) (fix : mate G r = r) (hs : s ∈ cells G) :
    M G r s ≤ 1 := by
  obtain ⟨le,num⟩ := doubles G hr
  have := le s hs
  rw [if_pos fix] at num
  exact Nat.le_of_lt_succ (lt_of_le_of_ne this (fun eq =>
    (card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,eq⟩⟩).ne' num))

private lemma only_path (hr : r ∈ cells G) (nf : mate G r ≠ r) :
    ∃! t, t ∈ cells G ∧ M G r t ≠ 0 ∧ M G t (mate G r) ≠ 0 := by
  have e := cell_square G hr (mate_info G hr).1
  rw [if_pos rfl,if_neg nf.symm] at e
  obtain ⟨t,ht,adj⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ t ∈ cells G, M G r t * M G t (mate G r)) ≠ 0 by omega)
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp adj
  refine ⟨t,⟨ht,a,b⟩,?_⟩
  rintro u ⟨hu,c,d⟩
  by_contra ne
  have z := sum_le_sum_of_subset (f := fun s => M G r s * M G s (mate G r))
    (insert_subset hu (singleton_subset_iff.mpr ht))
  rw [sum_pair ne] at z
  have := mul_ne_zero c d
  omega

private lemma paired_path (hr : r ∈ cells G) (nf : mate G r ≠ r) :
    ∃ x ∈ cells G, mate G x = x ∧ M G r x = 1 ∧
      ∀ t ∈ cells G, M G r t ≠ 0 → M G t (mate G r) ≠ 0 → t = x := by
  obtain ⟨x,⟨hx,a,b⟩,u⟩ := only_path G hr nf
  have p := (mate_info G hr).1
  have q := (mate_info G hx).1
  have fix : mate G x = x := u _ ⟨q,by rwa [← intertwine G hr hx,cell_sym G p hx],
    by rwa [intertwine G hx p,(mate_info G hr).2,cell_sym G hx hr]⟩
  have le := cell_binary G hx fix hr
  rw [cell_sym G hx hr] at le
  exact ⟨x,hx,fix,by omega,fun t ht c d => u _ ⟨ht,c,d⟩⟩

end Q11

/-- On 45 triples the defect step induces an involution with five or
45 fixed triples. The same degree function applies to this refinement. -/
theorem q11_triple_quotient (G : C4BookGraph 135 111) :
    (cells G).card = 45 ∧ (cells G).filter (fun r => mate G r = r) = small G ∧
    ((small G).card = 5 ∨ (small G).card = 45) ∧
    ∀ r ∈ cells G, r.card = 3 ∧ mate G r ∈ cells G ∧ mate G (mate G r) = r ∧
      M G r r = 0 ∧ M G r (mate G r) = 0 ∧ (∑ s ∈ cells G, M G r s) = 12 ∧
      #{s ∈ cells G | M G r s = 2} = (if mate G r = r then 0 else 1) ∧
      ∀ s ∈ cells G, M G r s ≤ 2 ∧ M G r s = M G s r ∧
        M G (mate G r) s = M G r (mate G s) ∧
        (∀ i ∈ r, (G.red i ∩ s).card = M G r s) ∧
        (∑ t ∈ cells G, M G r t * M G t s) + (if mate G r = s then 2 else 0) =
          3 + if r = s then 11 else 0 :=
  ⟨count_cells G,fixed G,(options G).imp_left And.left,fun _ hr =>
    ⟨three G hr,(mate_info G hr).1,(mate_info G hr).2,(zero_cells G hr).1,(zero_cells G hr).2,
      cell_row G hr,(doubles G hr).2,fun _ hs =>
        ⟨(doubles G hr).1 _ hs,cell_sym G hr hs,intertwine G hr hs,
          fun _ hi => cell_uniform G hr hs hi,cell_square G hr hs⟩⟩⟩

/-- Each pair of exchanged triples has a single intermediate triple.
That triple is fixed and is joined to each by a perfect matching. -/
theorem q11_mates_unique_intermediate (G : C4BookGraph 135 111) {r : Finset (Fin 135)}
    (hr : r ∈ cells G) (nf : mate G r ≠ r) :
    ∃ x ∈ cells G, mate G x = x ∧ M G r x = 1 ∧
      ∀ t ∈ cells G, M G r t ≠ 0 → M G t (mate G r) ≠ 0 → t = x :=
  paired_path G hr nf

namespace Q11

local notation "I" => Fin 45
local notation "F" => Fin 3
local notation "V" => Fin 135

/-- A common intermediate triple contributes once if the two matching
labels agree. A complemented matching reverses this test. -/
def hit (n : ℕ) (a b : F) : ℕ :=
  if n = 1 then (if a = b then 1 else 0) else
  if n = 2 then (if a ≠ b then 1 else 0) else 0

/-- The remaining finite problem. On a positive entry the labels are
mutually inverse permutations of three letters. At weight two the label
records the omitted edge. There is no label constraint on zero entries. -/
structure Lift45 where
  B : I → I → ℕ
  p : I → I
  label : I → I → F → F
  invol : ∀ i, p (p i) = i
  fixedCount : #{i | p i = i} = 5 ∨ #{i | p i = i} = 45
  sym : ∀ i j, B i j = B j i
  commute : ∀ i j, B (p i) j = B i (p j)
  diag : ∀ i, B i i = 0
  paired : ∀ i, B i (p i) = 0
  bound : ∀ i j, B i j ≤ 2
  degree : ∀ i, ∑ j, B i j = 12
  doubleCount : ∀ i, #{j | B i j = 2} = if p i = i then 0 else 1
  square : ∀ i j, (∑ t, B i t * B t j) + (if p i = j then 2 else 0) =
    3 + if i = j then 11 else 0
  inverse : ∀ i j, B i j ≠ 0 → ∀ a, label j i (label i j a) = a
  paths : ∀ i j, i ≠ j → p i ≠ j → ∀ a b,
    ∑ t, hit (B i t * B j t) (label i t a) (label j t b) = 1

private def tile (n : ℕ) (a : F) : Finset F :=
  if n = 1 then {a} else if n = 2 then univ.erase a else ∅

private lemma tile_size {n : ℕ} (h : n ≤ 2) (a : F) : (tile n a).card = n := by
  interval_cases n <;> simp [tile]

private lemma tile_pair {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2) (h : m*n ≤ 3) (a b : F) :
    (tile m a ∩ tile n b).card = hit (m*n) a b := by
  interval_cases m <;> interval_cases n <;> first
    | omega
    | by_cases e : a = b <;> simp [tile,hit,e,Ne.symm]

private lemma tile_diag {n : ℕ} (h : n ≤ 2) (a b : F) (ne : a ≠ b) :
    (tile n a ∩ tile n b).card = if n = 2 then 1 else 0 := by
  have eq : univ.erase a ∩ univ.erase b = (univ.erase a).erase b := by
    ext x; simp [and_comm]
  interval_cases n <;> simp [tile,eq,Ne.symm ne]

private lemma tile_choice (S : Finset F) (n : ℕ) (h : S.card = n) (le : n ≤ 2) :
    ∃ a : F, S = tile n a := by
  interval_cases n
  · exact ⟨0,by simpa [tile] using card_eq_zero.mp h⟩
  · obtain ⟨a,e⟩ := card_eq_one.mp h
    exact ⟨a,by simp [tile,e]⟩
  have c : Sᶜ.card = 1 := by rw [card_compl,h,Fintype.card_fin]
  obtain ⟨a,e⟩ := card_eq_one.mp c
  refine ⟨a,?_⟩
  rw [← compl_compl S,e]
  ext b
  simp [tile]

private lemma tile_rev {m : ℕ} {u v : F → F}
    (le : m ≤ 2) (ne : m ≠ 0) (h : ∀ a b, b ∈ tile m (u a) ↔ a ∈ tile m (v b)) (a : F) :
    v (u a) = a := by
  have e := h a (u a)
  interval_cases m
  · omega
  · simp [tile] at e; exact e.symm
  simp [tile] at e
  exact e.symm

variable (G : C4BookGraph 135 111)

/-- Number the triples, and independently number the three points in each. -/
private def index : I ≃ ↥(cells G) := (equivFinOfCardEq (count_cells G)).symm

private def points (i : I) : F ≃ ↥(index G i).val :=
  (equivFinOfCardEq (three G (index G i).property)).symm

private def point (i : I) (a : F) : V := (points G i a).val

private lemma point_mem (i : I) (a : F) : point G i a ∈ (index G i).val :=
  (points G i a).property

private lemma index_sum (f : Finset V → ℕ) :
    ∑ i, f (index G i).val = ∑ r ∈ cells G, f r :=
  ((index G).sum_comp (fun r => f r.val)).trans (sum_finset_coe f _)

private lemma point_sum (i : I) (S : Finset V) :
    #{a | point G i a ∈ S} = (S ∩ (index G i).val).card := by
  rw [card_filter,inter_comm,← filter_mem_eq_inter,card_filter]
  exact ((points G i).sum_comp (fun a => if a.val ∈ S then (1 : ℕ) else 0)).trans
    (sum_finset_coe (fun a => if a ∈ S then (1 : ℕ) else 0) _)

private def permute (i : I) : I :=
  (index G).symm ⟨mate G (index G i).val,(mate_info G (index G i).property).1⟩

private lemma idx (i : I) : (index G (permute G i)).val = mate G (index G i).val := by
  simp [permute]

private lemma idx_eq {i j : I} :
    (index G i).val = (index G j).val ↔ i = j :=
  ⟨fun h => (index G).injective (Subtype.ext h),fun h => by rw [h]⟩

private lemma permute_iff (i j : I) :
    permute G i = j ↔ mate G (index G i).val = (index G j).val := by
  rw [← idx,idx_eq]

private lemma fixed_number :
    #{i | permute G i = i} = (small G).card := by
  rw [← fixed,card_filter,card_filter,← index_sum]
  exact sum_congr rfl fun i _ => if_congr (permute_iff G i i) rfl rfl

private def weight (i j : I) := M G (index G i).val (index G j).val

private lemma weight_bound (i j) : weight G i j ≤ 2 :=
  (doubles G (index G i).property).1 _ (index G j).property

private lemma weight_sym (i j) : weight G i j = weight G j i :=
  cell_sym G (index G i).property (index G j).property

private lemma weight_square (i j) :
    (∑ t, weight G i t * weight G t j) + (if permute G i = j then 2 else 0) =
      3 + if i = j then 11 else 0 := by
  have e := cell_square G (index G i).property (index G j).property
  rw [← index_sum] at e
  simpa only [← permute_iff,idx_eq,weight] using e

private lemma pair_bound {i j : I} (ne : i ≠ j) (t : I) :
    weight G i t * weight G j t ≤ 3 := by
  have h := weight_square G i j
  rw [if_neg ne] at h
  have e := single_le_sum (f := fun s => weight G i s * weight G s j)
    (fun _ _ => Nat.zero_le _) (mem_univ t)
  rw [weight_sym G j t]
  omega

private lemma point_ne {i j : I} (ne : i ≠ j) (a b) : point G i a ≠ point G j b := by
  intro e
  have h := (part G (index G i).property _).mp (point_mem G i a)
  rw [e, (part G (index G j).property _).mp (point_mem G j b)] at h
  exact ne ((idx_eq G).mp h.symm)

private lemma one_common {i j : I} (ne : i ≠ j) (other : permute G i ≠ j) (a b) :
    (G.red (point G i a) ∩ G.red (point G j b)).card = 1 := by
  have z : point G j b ∉ (frame G).D (point G i a) := by
    intro edge
    have e := mate_at G edge
    rw [(part G (index G i).property _).mp (point_mem G i a),
      (part G (index G j).property _).mp (point_mem G j b)] at e
    exact other ((permute_iff G i j).mpr e)
  have diff := point_ne G ne a b
  obtain ⟨v,hv,gv⟩ := common G diff z
  exact le_antisymm (G.c4 diff) (card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,gv⟩⟩)

private lemma to_lift : ∃ L : Lift45, #{i | L.p i = i} = (small G).card := by
  have sel (i j : I) (a : F) : ∃ t : F,
      univ.filter (fun b => point G j b ∈ G.red (point G i a)) = tile (weight G i j) t := by
    apply tile_choice _ _ _ (weight_bound G i j)
    rw [point_sum]
    exact cell_uniform G (index G i).property (index G j).property (point_mem G i a)
  choose L hl using sel
  refine ⟨⟨weight G,permute G,L,?_,?_,weight_sym G,?_,?_,?_,weight_bound G,?_,?_,
    weight_square G,?_,?_⟩,fixed_number G⟩
  · intro i
    rw [permute_iff,idx,(mate_info G (index G i).property).2]
  · rw [fixed_number]
    exact (options G).imp_left And.left
  · intro i j
    rw [weight,weight,idx,idx]
    exact intertwine G (index G i).property (index G j).property
  · exact fun i => (zero_cells G (index G i).property).1
  · intro i
    rw [weight,idx]
    exact (zero_cells G (index G i).property).2
  · intro i
    have h := cell_row G (index G i).property
    rw [← index_sum] at h
    exact h
  · intro i
    have h := (doubles G (index G i).property).2
    rw [card_filter,← index_sum] at h
    rw [card_filter]
    refine Eq.trans (sum_congr rfl ?_) (h.trans (if_congr (permute_iff G i i).symm rfl rfl))
    exact fun _ _ => if_congr Iff.rfl rfl rfl
  · intro i j nz
    refine tile_rev (weight_bound G i j) nz (fun a b => ?_)
    rw [← hl,weight_sym G i j,← hl]
    simp only [mem_filter,mem_univ,true_and]
    exact G.symm
  intro i j ne other a b
  let S := G.red (point G i a) ∩ G.red (point G j b)
  have count := cell_sum G S (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at count
  rw [← index_sum] at count
  refine Eq.trans (sum_congr rfl ?_) (count.symm.trans (one_common G ne other a b))
  intro t _
  rw [← tile_pair (weight_bound G i t) (weight_bound G j t) (pair_bound G ne t),
    ← hl,← hl,← point_sum]
  congr 1
  ext c
  simp [S]

namespace Lift45

variable (L : Lift45)

private def red (x : I × F) : Finset (I × F) :=
  univ.filter fun y => y.2 ∈ tile (L.B x.1 y.1) (L.label x.1 y.1 x.2)

private lemma edge (i j : I) (a b : F) :
    (j,b) ∈ L.red (i,a) ↔ b ∈ tile (L.B i j) (L.label i j a) := by
  simp [red]

private lemma loop (x) : x ∉ L.red x := by
  rw [red,mem_filter]; simp [L.diag,tile]

private lemma rev {x y : I × F} : y ∈ L.red x ↔ x ∈ L.red y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  rw [edge,edge, L.sym j i]
  by_cases z : L.B i j = 0
  · simp [tile,z]
  have e : b = L.label i j a ↔ a = L.label j i b := by
    constructor
    · rintro rfl; exact (L.inverse i j z a).symm
    rintro rfl
    exact (L.inverse j i (by rwa [L.sym j i]) b).symm
  unfold tile
  split_ifs <;> simp [e]

private lemma valency (x) : (L.red x).card = 12 := by
  rw [red,card_filter,Fintype.sum_prod_type]
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,tile_size (L.bound _ _)]
  exact L.degree _

private lemma cap {x y} (ne : x ≠ y) : (L.red x ∩ L.red y).card ≤ 1 := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  have count : (L.red (i,a) ∩ L.red (j,b)).card =
      ∑ t, (tile (L.B i t) (L.label i t a) ∩ tile (L.B j t) (L.label j t b)).card := by
    rw [← filter_mem_eq_inter,red,red,filter_filter,card_filter,Fintype.sum_prod_type]
    simp only [mem_filter,mem_univ,true_and,← mem_inter, sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
  rw [count]
  by_cases ij : i = j
  · subst j
    have d (t : I) (_ : t ∈ univ) :
        (tile (L.B i t) (L.label i t a) ∩ tile (L.B i t) (L.label i t b)).card =
          if L.B i t = 2 then 1 else 0 := by
      by_cases z : L.B i t = 0
      · simp [z,tile]
      apply tile_diag (L.bound _ _)
      intro e
      have h := congrArg (L.label t i) e
      rw [L.inverse i t z,L.inverse i t z] at h
      exact ne (by rw [h])
    rw [sum_congr rfl d,sum_boole,Nat.cast_id,L.doubleCount]
    split <;> decide
  have e := L.square i j
  rw [if_neg ij] at e
  have per (t : I) (_ : t ∈ univ) := tile_pair (L.bound i t) (L.bound j t)
    (show L.B i t * L.B j t ≤ 3 by
      have w := single_le_sum (f := fun u => L.B i u * L.B u j) (fun _ _ => Nat.zero_le _) (mem_univ t)
      rw [L.sym j t]
      omega) (L.label i t a) (L.label j t b)
  rw [sum_congr rfl per]
  by_cases pair : L.p i = j
  · rw [if_pos pair] at e
    refine le_trans (sum_le_sum ?_) (show (∑ t, L.B i t * L.B t j) ≤ 1 by omega)
    intro t _
    rw [L.sym t j]
    unfold hit
    split_ifs <;> omega
  exact (L.paths i j ij pair a b).le

include L in
private lemma graph : Nonempty (C4BookGraph 135 111) := by
  refine C4BookGraph.of_finset univ L.red (by simp) L.loop L.rev L.cap ?_
  intro x _ y _ ne _
  have h := card_union_add_card_inter (L.red x) (L.red y)
  rw [L.valency,L.valency] at h
  have := L.cap ne
  rw [inter_univ]
  omega

end Lift45

end Q11

/-- The reduction preserves the number of triangular defect components. -/
theorem q11_lift_of_graph (G : C4BookGraph 135 111) :
    ∃ L : Lift45, #{i | L.p i = i} = (small G).card :=
  to_lift G

/-- An exact reduction to integer weights and three-letter permutations.
Both directions use only the displayed finite conditions. -/
theorem q11_iff_triple_lift : Nonempty (C4BookGraph 135 111) ↔ Nonempty Lift45 :=
  ⟨fun ⟨G⟩ => (to_lift G).nonempty,fun ⟨L⟩ => Lift45.graph L⟩

namespace Q11.Lift45

local notation "I" => Fin 45
variable (L : Lift45)

/-- One representative of each exchanged pair of triples. -/
def reps : Finset I := univ.filter fun i => i < L.p i

/-- Action on the differences of exchanged classes. -/
def signed (i j : I) : ℤ := (L.B i j : ℤ) - L.B i (L.p j)

private lemma decomp {R : Type} [AddCommMonoid R] (f : I → R) :
    ∑ i, f i = (∑ i ∈ L.reps, (f i + f (L.p i))) + ∑ i with L.p i = i, f i := by
  have e : ∑ i ∈ L.reps, f (L.p i) = ∑ i with L.p i < i, f i := by
    refine sum_bij' (fun i _ => L.p i) (fun i _ => L.p i) ?_ ?_
      (fun i _ => L.invol i) (fun i _ => L.invol i) (fun _ _ => rfl)
    · intro i hi
      simpa only [reps,mem_filter,mem_univ,true_and,L.invol] using hi
    intro i hi
    simpa only [reps,mem_filter,mem_univ,true_and,L.invol] using hi
  rw [sum_add_distrib,e,reps,sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (L.p i) i with h|h|h
  · rw [if_neg h.not_gt,if_pos h,if_neg h.ne,zero_add,add_zero]
  · simp [h]
  rw [if_pos h,if_neg h.not_gt,if_neg h.ne',add_zero,add_zero]

private lemma rep_ne {i : I} (hi : i ∈ L.reps) : L.p i ≠ i := (mem_filter.mp hi).2.ne'

private lemma nonmate {i j : I} (hi : i ∈ L.reps) (hj : j ∈ L.reps) : L.p i ≠ j := by
  intro e
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  rw [← e,L.invol] at b
  exact a.not_gt b

private lemma sym_signed (i j : I) : L.signed i j = L.signed j i := by
  rw [signed,signed,L.sym i j,← L.commute i j,L.sym (L.p i) j]

private lemma neg_signed (i j : I) : L.signed (L.p i) j = -L.signed i j := by
  rw [signed,signed,L.commute,L.commute,L.invol]
  omega

private lemma fixed_zero {i : I} (h : L.p i = i) (j : I) : L.signed i j = 0 := by
  have e := L.neg_signed i j
  rw [h] at e
  omega

private lemma orthogonal {i j : I} (hi : i ∈ L.reps) (hj : j ∈ L.reps) :
    (∑ t ∈ L.reps, L.signed i t * L.signed t j) = if i = j then 13 else 0 := by
  have lift : (∑ t, (L.B i t : ℤ) * L.signed t j) =
      ∑ t ∈ L.reps, L.signed i t * L.signed t j := by
    rw [L.decomp,sum_eq_zero (s := univ.filter fun t => L.p t = t) (fun t ht => by
      rw [L.fixed_zero (mem_filter.mp ht).2, mul_zero]), add_zero]
    refine sum_congr rfl fun t _ => ?_
    rw [L.neg_signed]
    unfold signed
    ring
  have e := L.square i j
  have g := L.square i (L.p j)
  rw [if_neg (L.nonmate hi hj), add_zero] at e
  rw [if_neg (Ne.symm (L.nonmate hj hi))] at g
  have iff : L.p i = L.p j ↔ i = j := (show Function.Involutive L.p from L.invol).injective.eq_iff
  rw [← lift]
  simp only [signed,mul_sub,sum_sub_distrib,← Nat.cast_mul,← Nat.cast_sum]
  by_cases a : i = j
  · rw [if_pos (iff.mpr a)] at g
    rw [if_pos a] at e ⊢
    omega
  rw [if_neg (mt iff.mp a)] at g
  rw [if_neg a] at e ⊢
  omega

private lemma support {i j : I} (hi : i ∈ L.reps) (hj : j ∈ L.reps) :
    |L.signed i j| = (L.B i j : ℤ) + L.B i (L.p j) := by
  have eq := L.square i (L.p i)
  rw [if_pos rfl,if_neg (Ne.symm (L.rep_ne hi))] at eq
  have b := sum_le_sum_of_subset (f := fun t => L.B i t * L.B t (L.p i))
    (show ({j,L.p j} : Finset I) ⊆ univ from subset_univ _)
  rw [sum_pair (Ne.symm (L.rep_ne hj)),L.sym j (L.p i),L.commute,
    L.sym (L.p j) (L.p i),L.commute,L.invol,
    mul_comm (L.B i (L.p j)) (L.B i j)] at b
  have e : L.B i j * L.B i (L.p j) = 0 := by omega
  rcases mul_eq_zero.mp e with z|z <;> simp [signed,z]

private lemma fixed_sum {i : I} (hi : i ∈ L.reps) :
    ∑ t with L.p t = t, L.B i t = 1 := by
  have e := L.square i (L.p i)
  rw [if_pos rfl,if_neg (Ne.symm (L.rep_ne hi)),L.decomp] at e
  have term (t) (ht : t ∈ L.reps) :
      L.B i t * L.B t (L.p i) + L.B i (L.p t) * L.B (L.p t) (L.p i) = 0 := by
    have h := L.support hi ht
    unfold signed at h
    rw [L.sym t (L.p i),L.commute,L.sym (L.p t) (L.p i),L.commute,L.invol]
    have z : L.B i t = 0 ∨ L.B i (L.p t) = 0 := by
      rw [abs_eq (by omega)] at h
      omega
    rcases z with z|z <;> simp [z]
  have sq (t) (ht : t ∈ univ.filter (fun t => L.p t = t)) :
      L.B i t * L.B t (L.p i) = L.B i t := by
    rw [L.sym t (L.p i),L.commute,(mem_filter.mp ht).2]
    have h := L.doubleCount t
    rw [if_pos (mem_filter.mp ht).2] at h
    have ne : L.B t i ≠ 2 := fun w =>
      (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,w⟩⟩).ne' h
    rw [L.sym t i] at ne
    have := L.bound i t
    interval_cases L.B i t <;> first | rfl | omega
  rw [sum_eq_zero term,zero_add,sum_congr rfl sq] at e
  change (∑ t with L.p t = t, L.B i t) + 2 = 3 + 0 at e
  omega

private lemma sign_row {i : I} (hi : i ∈ L.reps) :
    ∑ t ∈ L.reps, |L.signed i t| = 11 := by
  have row := L.degree i
  rw [L.decomp,L.fixed_sum hi] at row
  rw [sum_congr rfl (fun t ht => L.support hi ht)]
  simp only [← Nat.cast_add,← Nat.cast_sum]
  omega

end Q11.Lift45

/-- In the mixed case the difference of the two weights to each pair gives
a symmetric integral matrix of order twenty whose square is thirteen times
the identity. The absolute row sums retain the original degrees. -/
theorem q11_signed_twenty (L : Lift45) (five : #{i | L.p i = i} = 5) :
    L.reps.card = 20 ∧ ∀ i ∈ L.reps, L.signed i i = 0 ∧
      (∑ t ∈ L.reps, |L.signed i t|) = 11 ∧ ∀ j ∈ L.reps,
        L.signed i j = L.signed j i ∧ |L.signed i j| = (L.B i j : ℤ) + L.B i (L.p j) ∧
          (∑ t ∈ L.reps, L.signed i t * L.signed t j) = if i = j then 13 else 0 := by
  have eq := L.decomp (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin,five] at eq
  exact ⟨by omega,fun i hi => ⟨by simp [Lift45.signed,L.diag,L.paired],L.sign_row hi,
    fun j hj => ⟨L.sym_signed i j,L.support hi hj,L.orthogonal hi hj⟩⟩⟩

/-- The length classification sharpens the triangle bound on block degrees. -/
theorem q11_quotient_degree_le_two (G : C4BookGraph 135 111)
    {r s : Finset (Fin 135)} (hr : r ∈ cycles G) (hs : s ∈ cycles G) : M G r s ≤ 2 := by
  by_contra! h
  have b := block_bound G hr hs
  have e := Q11.balance G hr hs
  have l := either_size G hr
  have u := either_size G hs
  have k : 2 ≤ M G s r := by
    rcases l with z|z <;> rcases u with w|w <;> rw [z,w] at e <;> omega
  by_cases t : r.card = 3
  · have := Nat.mul_le_mul h (show 1 ≤ M G s r - 1 by omega)
    omega
  have f : 3 ≤ M G s r := by
    rcases l with z|z <;> rcases u with w|w <;> rw [z,w] at e <;> omega
  have := Nat.mul_le_mul h (show 2 ≤ M G s r - 1 by omega)
  omega

namespace Q11.Lift45

local notation "I" => Fin 45
local notation "F" => Fin 3
variable (L : Lift45)

/-- The label obtained by traversing two successive matching blocks. -/
def along (i t j : I) (a : F) := L.label t j (L.label i t a)

private lemma fixed_all (many : #{i | L.p i = i} = 45) (i : I) : L.p i = i := by
  have e : univ.filter (fun t => L.p t = t) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [many,card_univ,Fintype.card_fin])
  exact (mem_filter.mp (e.symm ▸ mem_univ i : i ∈ univ.filter (fun t => L.p t = t))).2

private lemma unit (many : #{i | L.p i = i} = 45) (i j) : L.B i j ≤ 1 := by
  have h := L.doubleCount i
  rw [if_pos (L.fixed_all many i)] at h
  have ne : L.B i j ≠ 2 := fun w =>
    (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,w⟩⟩).ne' h
  have := L.bound i j
  omega

private lemma via_iff (i t j : I) (a b : F) (e : L.B j t ≠ 0) :
    L.label i t a = L.label j t b ↔ L.along i t j a = b := by
  unfold along
  constructor
  · intro h
    rw [h,L.inverse j t e]
  intro h
  rw [← h,L.inverse t j (by rwa [L.sym t j])]

private lemma derange (f : F → F) (inj : Function.Injective f) (ne : ∀ a, f a ≠ a) :
    ∃ d : F, d ≠ 0 ∧ ∀ a, f a = a + d := by
  have cases3 (x : F) : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have a := ne 0
  have b := ne 1
  have c := ne 2
  have ab := inj.ne (by decide : (0 : F) ≠ 1)
  have ac := inj.ne (by decide : (0 : F) ≠ 2)
  have bc := inj.ne (by decide : (1 : F) ≠ 2)
  refine ⟨f 0,a,fun x => ?_⟩
  rcases cases3 x with rfl|rfl|rfl <;> omega

private lemma move (i j t u : I) (ne : i ≠ j) (other : L.p i ≠ j) (tu : t ≠ u)
    (t1 : L.B i t = 1) (t2 : L.B j t = 1) (u1 : L.B i u = 1) (u2 : L.B j u = 1) :
    ∃ d : F, d ≠ 0 ∧ ∀ a, L.along i u j a = L.along i t j a + d := by
  have back (r s k) (h : L.B r s = 1) (g : L.B k s = 1) (a : F) :
      L.along k s r (L.along r s k a) = a := by
    unfold along
    rw [L.inverse s k (by rw [L.sym s k,g]; decide),L.inverse r s (by omega)]
  have diff (a) : L.along i t j a ≠ L.along i u j a := by
    intro eq
    let b := L.along i u j a
    have e := L.paths i j ne other a b
    have h := sum_le_sum_of_subset
      (f := fun z => hit (L.B i z * L.B j z) (L.label i z a) (L.label j z b))
      (show ({t,u} : Finset I) ⊆ univ from subset_univ _)
    have ht := (L.via_iff i t j a b (by omega)).mpr eq
    have hu := (L.via_iff i u j a b (by omega)).mpr rfl
    rw [e,sum_pair tu,t1,t2,u1,u2,ht,hu] at h
    simp [hit] at h
  let f (z : F) := L.along i u j (L.along j t i z)
  have inj : Function.Injective f := by
    intro a b h
    have e := congrArg (L.along i t j ∘ L.along j u i) h
    simpa only [Function.comp_apply,f,back i u j u1 u2,back j t i t2 t1] using e
  have nf (z) : f z ≠ z := by
    have h := (diff (L.along j t i z)).symm
    rw [back j t i t2 t1] at h
    exact h
  obtain ⟨d,nz,e⟩ := derange f inj nf
  exact ⟨d,nz,fun a => by simpa only [f,back i t j t1 t2] using e (L.along i t j a)⟩

end Q11.Lift45

/-- In the all-triangle case the base is strongly regular with parameters
(45,12,3,3). Through two different common neighbors the composed
permutations differ by a nonzero translation, independent of the input. -/
theorem q11_all_triangles_srg (L : Lift45) (many : #{i | L.p i = i} = 45) :
    (∀ i j, L.B i j ≤ 1) ∧ (∀ i, #{t | L.B i t = 1} = 12) ∧
    ∀ i j, i ≠ j → #{t | L.B i t = 1 ∧ L.B j t = 1} = 3 ∧
      ∀ t u, t ≠ u → L.B i t = 1 → L.B j t = 1 → L.B i u = 1 → L.B j u = 1 →
        ∃ d : Fin 3, d ≠ 0 ∧ ∀ a, L.along i u j a = L.along i t j a + d := by
  refine ⟨L.unit many,?_,?_⟩
  · intro i
    rw [card_filter,← L.degree i]
    exact sum_congr rfl fun t _ => by have := L.unit many i t; split <;> omega
  intro i j ne
  have other : L.p i ≠ j := by rwa [L.fixed_all many]
  refine ⟨?_,fun t u => L.move i j t u ne other⟩
  have sq := L.square i j
  rw [if_neg ne,if_neg other,add_zero,add_zero] at sq
  rw [card_filter,← sq]
  refine sum_congr rfl fun t _ => ?_
  rw [L.sym t j]
  have h := L.unit many i t
  have g := L.unit many j t
  interval_cases L.B i t <;> interval_cases L.B j t <;> decide

/-- A two-step path involving one complemented block determines the
permutation on the other, ordinary path between the same two triples. -/
theorem q11_complemented_path (L : Lift45) {i j t u : Fin 45}
    (ne : i ≠ j) (other : L.p i ≠ j) (tu : t ≠ u)
    (w : L.B i t * L.B j t = 2) (z : L.B i u * L.B j u = 1) :
    L.along i t j = L.along i u j := by
  funext a
  let b := L.along i u j a
  have v : L.B j t ≠ 0 := by intro e; rw [e,mul_zero] at w; omega
  have f : L.B j u ≠ 0 := by intro e; rw [e,mul_zero] at z; omega
  by_contra diff
  have ht := mt (L.via_iff i t j a b v).mp diff
  have hu := (L.via_iff i u j a b f).mpr rfl
  have h := sum_le_sum_of_subset
    (f := fun s => hit (L.B i s * L.B j s) (L.label i s a) (L.label j s b))
    (show ({t,u} : Finset (Fin 45)) ⊆ univ from subset_univ _)
  rw [L.paths i j ne other a b,sum_pair tu,w,z] at h
  simp [hit,ht,hu] at h

namespace Q11.Lift45

local notation "I" => Fin 45
variable (L : Lift45)

/-- Absolute weights on the representatives of the exchanged pairs. -/
def H (i j : I) := L.B i j + L.B i (L.p j)

private lemma anchor :
    ∃ g : I → I, ∀ i ∈ L.reps, L.p (g i) = g i ∧
      ∀ x, L.p x = x → L.B i x = if g i = x then 1 else 0 := by
  let X := univ.filter fun t => L.p t = t
  have pick (i : I) : ∃ t : I, i ∈ L.reps → t ∈ X ∧ L.B i t ≠ 0 := by
    by_cases h : i ∈ L.reps
    · obtain ⟨t,ht,v⟩ := exists_ne_zero_of_sum_ne_zero
        (show ∑ t ∈ X, L.B i t ≠ 0 from (L.fixed_sum h).trans_ne one_ne_zero)
      exact ⟨t,fun _ => ⟨ht,v⟩⟩
    exact ⟨i,fun hi => (h hi).elim⟩
  choose g hg using pick
  refine ⟨g,fun i hi => ?_⟩
  obtain ⟨m,nz⟩ := hg i hi
  refine ⟨(mem_filter.mp m).2,fun x hx => ?_⟩
  have e : ∑ t ∈ X, L.B i t = 1 := L.fixed_sum hi
  split
  · rename_i h
    have := single_le_sum (f := fun t => L.B i t) (fun _ _ => Nat.zero_le _) m
    rw [← h]
    omega
  rename_i h
  have z := sum_le_sum_of_subset (f := fun t => L.B i t)
    (insert_subset m (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hx⟩)))
  rw [sum_pair h,e] at z
  omega

private lemma four_each (five : #{i | L.p i = i} = 5)
    (g : I → I) (hg : ∀ i ∈ L.reps, L.p (g i) = g i ∧
      ∀ x, L.p x = x → L.B i x = if g i = x then 1 else 0) :
    ∀ x, L.p x = x → #{i ∈ L.reps | g i = x} = 4 := by
  let X := univ.filter fun t => L.p t = t
  have total : ∑ x ∈ X, #{i ∈ L.reps | g i = x} = 20 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (i) (hi : i ∈ L.reps) : ∑ x ∈ X, (if g i = x then 1 else 0 : ℕ) = 1 :=
      sum_ite_eq_of_mem X _ (fun _ => 1) (mem_filter.mpr ⟨mem_univ _,(hg i hi).1⟩)
    rw [sum_const_nat eq, (q11_signed_twenty L five).1]
  have low (x) (hx : x ∈ X) : 4 ≤ #{i ∈ L.reps | g i = x} := by
    have fx := (mem_filter.mp hx).2
    have row := L.degree x
    rw [L.decomp] at row
    have le : ∑ t ∈ X, L.B x t ≤ 4 := by
      rw [← sum_erase_add _ _ hx,L.diag,add_zero]
      have h := sum_le_card_nsmul (X.erase x) (fun t => L.B x t) 1 (fun t _ => by
        have d := L.doubleCount x
        rw [if_pos fx] at d
        have z : L.B x t ≠ 2 := fun w =>
          (card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,w⟩⟩).ne' d
        have := L.bound x t
        omega)
      rwa [card_erase_of_mem hx, show X.card = 5 from five, smul_eq_mul, mul_one] at h
    have term (t) (ht : t ∈ L.reps) :
        L.B x t + L.B x (L.p t) = 2 * (if g t = x then 1 else 0) := by
      rw [← L.commute,fx,L.sym x t,(hg t ht).2 x fx,two_mul]
    rw [sum_congr rfl term,← mul_sum, sum_boole,Nat.cast_id] at row
    change (∑ t with L.p t = t, L.B x t) ≤ 4 at le
    omega
  have eq := (sum_eq_sum_iff_of_le low).mp (by
    rw [total,sum_const,show X.card = 5 from five]; rfl)
  exact fun x hx => (eq x (mem_filter.mpr ⟨mem_univ _,hx⟩)).symm

private lemma absolute_square (g : I → I) (hg : ∀ i ∈ L.reps, L.p (g i) = g i ∧
      ∀ x, L.p x = x → L.B i x = if g i = x then 1 else 0)
    {i j : I} (hi : i ∈ L.reps) (hj : j ∈ L.reps) :
    (∑ t ∈ L.reps, L.H i t * L.H t j) + (if g i = g j then 2 else 0) =
      6 + if i = j then 9 else 0 := by
  have eq : ∑ t, L.B i t * (L.B t j + L.B t (L.p j)) = 6 + if i = j then 9 else 0 := by
    simp only [mul_add,sum_add_distrib]
    have a := L.square i j
    have b := L.square i (L.p j)
    rw [if_neg (L.nonmate hi hj),add_zero] at a
    rw [if_neg (Ne.symm (L.nonmate hj hi))] at b
    have inj : L.p i = L.p j ↔ i = j := (show Function.Involutive L.p from L.invol).injective.eq_iff
    split_ifs at * <;> omega
  rw [L.decomp] at eq
  have pair (t) (_ : t ∈ L.reps) :
      L.B i t * (L.B t j + L.B t (L.p j)) + L.B i (L.p t) *
        (L.B (L.p t) j + L.B (L.p t) (L.p j)) = L.H i t * L.H t j := by
    rw [L.commute,L.commute,L.invol]
    unfold H
    ring
  have fix (x) (hx : x ∈ univ.filter fun x => L.p x = x) :
      L.B i x * (L.B x j + L.B x (L.p j)) =
        if g j = x then (if g i = g j then 2 else 0) else 0 := by
    have f := (mem_filter.mp hx).2
    rw [← L.commute,f,L.sym x j,(hg i hi).2 x f,(hg j hj).2 x f]
    split_ifs <;> first | rfl | omega
  rw [sum_congr rfl pair,sum_congr rfl fix,
    sum_ite_eq_of_mem (univ.filter fun x => L.p x = x) (g j) (fun _ => if g i = g j then 2 else 0)
      (mem_filter.mpr ⟨mem_univ _,(hg j hj).1⟩)] at eq
  exact eq

end Q11.Lift45

/-- The absolute weights have five groups of four. Their row inner
products are four within a group and six between groups, with norm
squared thirteen. Their signs must simultaneously satisfy orthogonality. -/
theorem q11_signed_groups (L : Lift45) (five : #{i | L.p i = i} = 5) :
    ∃ g : Fin 45 → Fin 45,
      (∀ x, L.p x = x → #{i ∈ L.reps | g i = x} = 4) ∧
      ∀ i ∈ L.reps, L.p (g i) = g i ∧ L.B i (g i) = 1 ∧
        ∀ j ∈ L.reps, (L.H i j : ℤ) = |L.signed i j| ∧
          (∑ t ∈ L.reps, L.H i t * L.H t j) + (if g i = g j then 2 else 0) =
            6 + if i = j then 9 else 0 := by
  obtain ⟨g,hg⟩ := L.anchor
  refine ⟨g,L.four_each five g hg,fun i hi =>
    ⟨(hg i hi).1,by rw [(hg i hi).2 _ (hg i hi).1,if_pos rfl], fun j hj =>
      ⟨?_,L.absolute_square g hg hi hj⟩⟩⟩
  rw [L.support hi hj,Lift45.H,Nat.cast_add]

end
