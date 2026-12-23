import Gap5SquaresAndUniform
import OddGap6Closures
import BookGeneralGapRegular
import AllGapBookRegular
import Gap5RegularCompleteMod4
import BookSRGAndVarianceBounds
import Gap3UnconditionalAndSymplecticExact
import BookPaleyExactFamilies
import BookB1ExactTheorem
import BookGeneralBoundsAndExactTable
import BookSRGFermatAndSmallEigenvalue
import BookB314NeighborhoodStructure
import BookSRGUniversalObstructions

/-!
# Book Ramsey bounds and extremal red neighbourhoods

In a colouring avoiding a red two-page book, every red neighbourhood is a
matching together with isolated vertices. Counting blue pages at a nonedge
forces a perfect matching at the degree bound and excludes any vertex
outside the resulting join.
-/

open UniversalCompass Finset

variable {N n : ℕ} (G : BookGraph N 2 n) {v a b : Fin N}

@[simp] private lemma mem_red : a ∈ G.redNbrs v ↔ G.A v a = 1 := by
  simp [BookGraph.redNbrs]

@[simp] private lemma mem_inside :
    b ∈ G.inside v a ↔ G.A v b = 1 ∧ G.A a b = 1 := by
  simp [BookGraph.inside]

private lemma red_ne (h : G.A a b = 1) : a ≠ b := by
  rintro rfl
  simp [G.loopless] at h

private lemma red_card (v : Fin N) : ((G.redNbrs v).card : ℤ) = G.deg v := by
  unfold BookGraph.redNbrs BookGraph.deg
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by rcases G.zero_one v i with h | h <;> simp [h]

/-- Every red neighbourhood consists of isolated vertices and disjoint edges. -/
theorem book2_red_nbhd_deg_le_one (v u : Fin N) (e : G.A v u = 1) :
    (G.inside v u).card ≤ 1 := by
  have he : G.inside v u = univ.filter fun w => G.A v w = 1 ∧ G.A w u = 1 := by
    ext w
    simp [G.symm u w]
  have h := G.red_book v u (red_ne G e) e
  rw [he]
  apply Int.ofNat_le.mp
  rw [← sum_boole]
  refine le_trans (sum_le_sum ?_) (h.trans (by decide))
  intro w _
  rcases G.zero_one v w with p | p <;> rcases G.zero_one w u with q | q <;> simp [p, q]

/-- Each ordered red edge extends to at most one ordered red triangle. -/
theorem book2_red_triangles_le_deg_sum :
    ∑ v, ∑ u, ∑ w, G.A v u * G.A u w * G.A w v ≤ ∑ v, G.deg v := by
  refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
  simp only [mul_assoc, ← mul_sum]
  rcases G.zero_one v u with h | h
  · simp [h]
  · have e := (G.symm u v).trans h
    simpa [h] using G.red_book u v (red_ne G e) e

/-- Goodman's degree-sum inequality for a forbidden red two-page book. -/
theorem book2_goodman_deg_sum :
    (N : ℤ) * (N - 1) * (N - (n : ℤ) - 1) ≤
      ∑ v, ((3 * (N : ℤ) - n - 1) * G.deg v - 3 * G.deg v ^ 2) := by
  have h := book_goodman_variance_bound _ _ _ G
  have hs (v) : (6 * G.deg v - 3 * ((N : ℤ) - 1) + ((n : ℤ) - (↑(2 : ℕ) : ℤ))) ^ 2 =
      (3 * (N : ℤ) - n - 1) ^ 2 -
      12 * ((3 * (N : ℤ) - n - 1) * G.deg v - 3 * G.deg v ^ 2) := by
    push_cast
    ring
  simp only [hs, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, ← mul_sum] at h
  push_cast at h
  simp only [sum_sub_distrib, ← mul_sum]
  linarith only [h]

/-- The quadratic bound holds at every positive order. -/
theorem book2_universal_quadratic_le (hN : 1 ≤ N) (G : BookGraph N 2 n) :
    12 * ((N : ℤ) - 1) * (N - (n : ℤ) - 1) ≤ (3 * (N : ℤ) - n - 1) ^ 2 := by
  have h := book_goodman_variance_bound _ _ _ G
  have t := (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans h
  push_cast at t
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < N by omega)
  linarith only [t]

/-! ## Saturation of the blue page bound -/

/-- A blue pair in a large red neighbourhood exhausts its common blue pages there. -/
private lemma tight_pair (hd : n + 3 ≤ (G.redNbrs v).card)
    (ha : G.A v a = 1) (hb : G.A v b = 1) (hab : a ≠ b) (e : G.A a b = 0) :
    (G.redNbrs v).card = n + 3 ∧ (G.inside v a).card = 1 ∧
    ∀ x, x ≠ a → x ≠ b → G.A x a = 0 → G.A x b = 0 → G.A v x = 1 := by
  let R := G.inside v a ∪ G.inside v b
  let B := univ.filter fun w => w ≠ a ∧ w ≠ b ∧ G.A a w = 0 ∧ G.A w b = 0
  let S := insert a (insert b (R ∪ B))
  have sub : G.redNbrs v ⊆ S := by
    intro w hw
    have := G.zero_one a w
    have := G.zero_one b w
    have := G.symm w b
    simp only [S, R, B, mem_red, mem_insert, mem_union, mem_inside, mem_filter, mem_univ] at *
    grind
  have pages := G.blue_book a b hab e
  rw [sum_boole] at pages
  change (B.card : ℤ) ≤ n - 1 at pages
  have bound : S.card ≤ n + 1 + (G.inside v a).card + (G.inside v b).card := by
    have h₁ : S.card ≤ (insert b (R ∪ B)).card + 1 := card_insert_le _ _
    have h₂ := card_insert_le b (R ∪ B)
    have h₃ := card_union_le R B
    have h₄ : R.card ≤ (G.inside v a).card + (G.inside v b).card := card_union_le _ _
    omega
  have := book2_red_nbhd_deg_le_one G v a ha
  have := book2_red_nbhd_deg_le_one G v b hb
  have := card_le_card sub
  refine ⟨by omega, by omega, ?_⟩
  intro x hxa hxb ea eb
  rw [← mem_red, eq_of_subset_of_card_le sub (by omega)]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
    (mem_filter.mpr ⟨mem_univ _, hxa, hxb, (G.symm a x).trans ea, eb⟩)))

private lemma large_nbhd (hd : n + 3 ≤ (G.redNbrs v).card) (ha : G.A v a = 1) :
    (G.redNbrs v).card = n + 3 ∧ (G.inside v a).card = 1 := by
  have := book2_red_nbhd_deg_le_one G v a ha
  have := card_insert_le a (G.inside v a)
  obtain ⟨b, hb, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a (G.inside v a)).card < (G.redNbrs v).card by omega)
  simp only [mem_insert, mem_inside, mem_red, not_or] at hb hn
  have h := tight_pair G hd ha hb (Ne.symm hn.1)
    ((G.zero_one a b).resolve_right fun e => hn.2 ⟨hb, e⟩)
  exact ⟨h.1, h.2.1⟩

/-- The maximum red degree is at most three more than the blue book size. -/
theorem book2_deg_le_add_three (v : Fin N) : G.deg v ≤ (n : ℤ) + 3 := by
  rw [← red_card]
  by_contra! h
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (G.redNbrs v).card by omega)
  have := (large_nbhd G (by omega) ((mem_red G).mp ha)).1
  omega

private def component (v a : Fin N) := insert a (G.inside v a)

private lemma inside_singleton (ha : G.A v a = 1) (hb : G.A v b = 1) (e : G.A a b = 1) :
    G.inside v a = {b} := by
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_inside G).mpr ⟨hb, e⟩))
    (by rw [card_singleton]; exact book2_red_nbhd_deg_le_one G v a ha)

private lemma component_iff (ha : G.A v a = 1) :
    b ∈ component G v a ↔ G.A v b = 1 ∧ component G v b = component G v a := by
  constructor
  · intro h
    rcases mem_insert.mp h with rfl | hb
    · exact ⟨ha, rfl⟩
    obtain ⟨hv, e⟩ := (mem_inside G).mp hb
    refine ⟨hv, ?_⟩
    unfold component
    rw [inside_singleton G ha hv e, inside_singleton G hv ha ((G.symm b a).trans e),
      pair_comm]
  · rintro ⟨_, h⟩
    rw [← h]
    exact mem_insert_self _ _

/-- At degree `n + 3` the red neighbourhood is a perfect matching. -/
theorem book2_deg_eq_add_three_forces_matching (v : Fin N) (hd : G.deg v = (n : ℤ) + 3) :
    (∀ a, G.A v a = 1 → (G.inside v a).card = 1) ∧ 2 ∣ n + 3 := by
  have hc : (G.redNbrs v).card = n + 3 := by rw [← red_card] at hd; omega
  have reg (a) (ha : G.A v a = 1) := (large_nbhd G hc.ge ha).2
  refine ⟨reg, ?_⟩
  let f := component G v
  rw [← hc, card_eq_sum_card_fiberwise (f := f) (t := (G.redNbrs v).image f)
    (fun a ha => mem_image_of_mem f ha)]
  apply dvd_sum
  intro s hs
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
  rw [mem_red] at ha
  have hf : ((G.redNbrs v).filter fun b => f b = f a) = f a := by
    ext b
    rw [mem_filter, mem_red]
    exact (component_iff G ha).symm
  rw [hf, show f a = insert a (G.inside v a) from rfl, card_insert_of_notMem
    (by simp [G.loopless]), reg a ha]

/-- Every vertex outside the join must miss a red edge to at least one endpoint
of each matched pair, whereas two such misses in different pairs form a blue book. -/
theorem book2_deg_le_add_two_of_ge_add_five (hN : n + 5 ≤ N) (v : Fin N) :
    G.deg v ≤ (n : ℤ) + 2 := by
  by_contra! h
  have hd : G.deg v = (n : ℤ) + 3 := by have := book2_deg_le_add_three G v; omega
  have hc : (G.redNbrs v).card = n + 3 := by rw [← red_card] at hd; omega
  have reg := (book2_deg_eq_add_three_forces_matching G v hd).1
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert v (G.redNbrs v)).card < (univ : Finset (Fin N)).card by
      rw [card_fin]
      have := card_insert_le v (G.redNbrs v)
      omega)
  simp only [mem_insert, mem_red, not_or] at hx
  have miss (u) (hu : G.A v u = 1) :
      ∃ a, G.A v a = 1 ∧ component G v a = component G v u ∧ G.A x a = 0 := by
    rcases G.zero_one x u with eu | eu
    · exact ⟨u, hu, rfl, eu⟩
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (G.inside v u).card by rw [reg u hu]; decide)
    have hm := (component_iff G hu).mp (mem_insert_of_mem ha)
    have e := ((mem_inside G).mp ha).2
    refine ⟨a, hm.1, hm.2, (G.zero_one x a).resolve_right fun ea => hx.1 ?_⟩
    apply card_le_one_iff.mp (book2_red_nbhd_deg_le_one G u a e)
    · exact (mem_inside G).mpr ⟨(G.symm u x).trans eu, (G.symm a x).trans ea⟩
    · exact (mem_inside G).mpr ⟨(G.symm u v).trans hu, (G.symm a v).trans hm.1⟩
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (G.redNbrs v).card by omega)
  obtain ⟨a, ha, _, ea⟩ := miss u ((mem_red G).mp hu)
  obtain ⟨w, hw, hw'⟩ := exists_mem_notMem_of_card_lt_card
    (show (component G v a).card < (G.redNbrs v).card by
      unfold component
      have := card_insert_le a (G.inside v a)
      have := reg a ha
      omega)
  rw [mem_red] at hw
  obtain ⟨b, hb, he, eb⟩ := miss w hw
  have hn : b ∉ component G v a := fun hba =>
    hw' ((component_iff G ha).mpr ⟨hw, he.symm.trans ((component_iff G ha).mp hba).2⟩)
  simp only [component, mem_insert, mem_inside, hb, true_and, not_or] at hn
  have pair := tight_pair G hc.ge ha hb (Ne.symm hn.1) ((G.zero_one a b).resolve_right hn.2)
  exact hx.2 (pair.2.2 x (by rintro rfl; exact hx.2 ha) (by rintro rfl; exact hx.2 hb) ea eb)

/-! ## The join of one vertex and a matching -/

namespace MatchingJoin

variable {t : ℕ}

private def index (i : Fin (2 * t + 1)) := (i.val - 1) / 2

private def block (t k : ℕ) :=
  univ.filter fun i : Fin (2 * t + 1) => i ≠ 0 ∧ index i = k

private lemma block_card {k : ℕ} (hk : k < t) : (block t k).card = 2 := by
  let a : Fin (2 * t + 1) := ⟨2 * k + 1, by omega⟩
  let b : Fin (2 * t + 1) := ⟨2 * k + 2, by omega⟩
  have he : block t k = {a, b} := by
    ext i
    simp only [block, index, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      ne_eq, Fin.ext_iff, Fin.val_zero, a, b]
    omega
  rw [he, card_pair (by simp [a, b])]

private def edge (i j : Fin (2 * t + 1)) : ℤ :=
  if i ≠ j ∧ (i = 0 ∨ j = 0 ∨ index i = index j) then 1 else 0

private lemma red (i j : Fin (2 * t + 1)) (h : edge i j = 1) :
    ∑ w, edge i w * edge w j ≤ (↑(2 : ℕ) : ℤ) - 1 := by
  simp [edge] at h
  obtain ⟨k, hk, hi, hj⟩ : ∃ k < t, (i = 0 ∨ index i = k) ∧ (j = 0 ∨ index j = k) := by
    by_cases hz : i = 0
    · exact ⟨index j, by unfold index; omega, .inl hz, .inr rfl⟩
    · exact ⟨index i, by unfold index; omega, .inr rfl, by grind⟩
  let S := insert (0 : Fin (2 * t + 1)) (block t k)
  have hc : S.card = 3 := by
    unfold S
    rw [card_insert_of_notMem (by simp [block]), block_card hk]
  have sub : ({i, j} : Finset _) ⊆ S := by
    simp [S, block]
    grind
  have hd : (S \ {i, j}).card = 1 := by
    rw [card_sdiff_of_subset sub, hc, card_pair h.1]
  calc
    _ ≤ ∑ w, if w ∈ S \ {i, j} then (1 : ℤ) else 0 := by
      refine sum_le_sum fun w _ => ?_
      simp only [edge, S, block, mem_sdiff, mem_insert, mem_singleton, mem_filter, mem_univ]
      split_ifs <;> first | decide | grind
    _ = _ := by rw [sum_boole, filter_mem_eq_inter, univ_inter, hd]; norm_num

private lemma blue (ht : 2 ≤ t) (i j : Fin (2 * t + 1)) (hne : i ≠ j) (e : edge i j = 0) :
    (∑ w, if w ≠ i ∧ w ≠ j ∧ edge i w = 0 ∧ edge w j = 0 then (1 : ℤ) else 0) ≤
      ↑(2 * t - 3 : ℕ) - 1 := by
  simp [edge, hne] at e
  have hi : index i < t := by unfold index; omega
  have hj : index j < t := by unfold index; omega
  have hd : Disjoint (block t (index i)) (block t (index j)) := by
    simp only [disjoint_left, block, mem_filter]
    grind
  let S := insert (0 : Fin (2 * t + 1)) (block t (index i) ∪ block t (index j))
  have hc : S.card = 5 := by
    unfold S
    rw [card_insert_of_notMem (by simp [block]), card_union_of_disjoint hd,
      block_card hi, block_card hj]
  rw [sum_boole]
  have hl : (univ \ S).card = 2 * t + 1 - 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_fin, hc]
  refine le_trans (Int.ofNat_le.mpr (card_le_card (t := univ \ S) ?_)) (by omega)
  intro w hw
  simp only [mem_filter, edge, ite_eq_right_iff] at hw
  simp only [mem_sdiff, S, mem_insert, mem_union, block, mem_filter, mem_univ]
  grind

/-- Vertex zero is the hub. Each consecutive pair of nonzero vertices spans a red edge. -/
def graph (t : ℕ) (ht : 2 ≤ t) : BookGraph (2 * t + 1) 2 (2 * t - 3) where
  A := edge
  symm i j := by simp only [edge]; split_ifs <;> grind
  loopless i := by simp [edge]
  zero_one i j := by unfold edge; split <;> simp
  red_book i j _ := red i j
  blue_book := blue ht

end MatchingJoin

/-- At order `n + 4`, the join of a hub and `t` disjoint edges attains degree `n + 3`. -/
theorem book2_deg_eq_add_three_sharp_witness (t : ℕ) (ht : 2 ≤ t) :
    ∃ H : BookGraph (2 * t + 1) 2 (2 * t - 3),
      H.deg 0 = ↑(2 * t - 3 : ℕ) + 3 ∧ H.deg 0 = 2 * (t : ℤ) := by
  refine ⟨MatchingJoin.graph t ht, ?_⟩
  have h (i : Fin (2 * t)) : 0 ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp [BookGraph.deg, MatchingJoin.graph, Fin.sum_univ_succ, MatchingJoin.edge, h]
  omega

/-! ## Restriction to a blue neighbourhood -/

private lemma blue_order (v : Fin N) :
    (G.blueNbrs v).card = N - 1 - (G.deg v).toNat := by
  have he : G.blueNbrs v = univ \ insert v (G.redNbrs v) := by
    ext x
    have := G.zero_one v x
    simp only [BookGraph.blueNbrs, mem_filter, mem_univ, mem_sdiff, mem_insert, mem_red]
    grind
  rw [he, card_sdiff_of_subset (subset_univ _), card_fin,
    card_insert_of_notMem (by simp [G.loopless]), ← red_card]
  omega

/-- The blue neighbours inherit the colouring in increasing vertex order.
The omitted vertex supplies one blue page at every remaining blue edge. -/
def book2_blue_nbhd_subproblem (H : BookGraph N 2 (n + 1)) (v : Fin N) :
    BookGraph (N - 1 - (H.deg v).toNat) 2 n := by
  have hc := blue_order H v
  let e := ((H.blueNbrs v).orderEmbOfFin hc).toEmbedding
  have em (i) : e i ≠ v ∧ H.A v (e i) = 0 :=
    (mem_filter.mp (orderEmbOfFin_mem _ hc i)).2
  refine ⟨fun i j => H.A (e i) (e j), fun _ _ => H.symm _ _,
    fun _ => H.loopless _, fun _ _ => H.zero_one _ _, ?_, ?_⟩
  · intro i j hij h
    let f k := H.A (e i) k * H.A k (e j)
    change ∑ k, f (e k) ≤ _
    rw [← sum_map]
    refine le_trans (sum_le_univ_sum_of_nonneg ?_) (H.red_book _ _ (e.injective.ne hij) h)
    intro k
    exact mul_nonneg (by have := H.zero_one (e i) k; omega)
      (by have := H.zero_one k (e j); omega)
  · intro i j hij h
    let f k : ℤ := if k ≠ e i ∧ k ≠ e j ∧ H.A (e i) k = 0 ∧ H.A k (e j) = 0 then 1 else 0
    have hnv : v ∉ univ.map e := by
      intro hm
      obtain ⟨k, _, hk⟩ := mem_map.mp hm
      exact (em k).1 hk
    have hv : f v = 1 := by
      simp [f, (em i).1.symm, (em j).1.symm, H.symm (e i) v, (em i).2, (em j).2]
    have hs : ∑ k ∈ insert v (univ.map e), f k ≤ (↑(n + 1 : ℕ) : ℤ) - 1 :=
      (sum_le_univ_sum_of_nonneg (fun k => by unfold f; split <;> decide)).trans
        (H.blue_book _ _ (e.injective.ne hij) h)
    rw [sum_insert hnv, hv, sum_map] at hs
    simp only [f, Ne, e.injective.eq_iff] at hs
    simp only [Ne]
    omega

/-- The embedding covers exactly the blue neighbourhood and preserves both colours. -/
theorem book2_blue_nbhd_subproblem_induced (H : BookGraph N 2 (n + 1)) (v : Fin N) :
    ∃ e : Fin (N - 1 - (H.deg v).toNat) ↪ Fin N, univ.map e = H.blueNbrs v ∧
      ∀ i j, (book2_blue_nbhd_subproblem H v).A i j = H.A (e i) (e j) := by
  exact ⟨_, map_orderEmbOfFin_univ _ (blue_order H v), fun _ _ => rfl⟩

/-- An upper bound for the smaller book yields a minimum red degree. -/
theorem book2_min_deg_of_subproblem_unsat {M : ℕ} (h : BookGraph M 2 n → False)
    (H : BookGraph N 2 (n + 1)) (v : Fin N) : (N : ℤ) - M ≤ H.deg v := by
  have := red_card H v
  by_contra! hlt
  exact h ((book2_blue_nbhd_subproblem H v).restrict (by omega))

/-! ## Exact families, universal bounds and regularity obstructions -/

open Filter Topology

/-- Exact book Ramsey families and general upper bounds, the restrictions on
regular colourings at critical order, and the degree bounds for red books
with two or three pages. -/
theorem paper2_book_master_summary :
    (∀ q : ℕ, IsPrimePow q → q % 4 = 1 →
      IsExactBook ((q - 1) / 4) ((q - 1) / 4) (q + 1) ∧
      IsExactBook ((q - 1) / 2) ((q + 1) / 2) (2 * q + 1)) ∧
    (∀ a : ℕ, 2 ≤ a → IsExactBook (4^(a - 1) - 2) (4^(a - 1) + 1) (4^a)) ∧
    IsExactBook 1 1 6 ∧ (∀ n : ℕ, 2 ≤ n → IsExactBook 1 n (2 * n + 3)) ∧
    (∀ (N m n : ℕ) (H : BookGraph N m n),
      3 * (N : ℤ) * (N - 1) * (N - 2 * ((m : ℤ) + n) - 1) +
        ∑ v, (6 * H.deg v - 3 * ((N : ℤ) - 1) + ((n : ℤ) - m)) ^ 2 ≤
      (N : ℤ) * ((n : ℤ) - m) ^ 2) ∧
    (∀ m n : ℕ, 1 ≤ m → m ≤ n →
      BookGraph (2 * (m + n) + 2 + (n - m) ^ 2 / (6 * (m + n))) m n → False) ∧
    (∀ m : ℕ, 1 ≤ m →
      (BookGraph (4*m + 2) m m → False) ∧
      (BookGraph (4*m + 3) m (m + 1) → False) ∧
      (m ≠ 4 → BookGraph (4*m + 5) m (m + 2) → False) ∧
      (BookGraph (4*m + 8) m (m + 3) → False) ∧
      (¬ IsSquare (m + 2) → BookGraph (4*m + 7) m (m + 3) → False) ∧
      (∀ H : BookGraph (4*m + 7) m (m + 3),
        (∀ v, H.deg v = 2 * (m : ℤ) + 2) ∧ IsSquare (m + 2))) ∧
    IsExactBook 4 6 22 ∧ IsExactBook 3 6 19 ∧ IsExactBook 5 8 27 ∧ IsExactBook 6 9 31 ∧
    (∀ d : ℕ, 1 ≤ d →
      Tendsto (fun n => ((AllGapReg.regularIndices d n).card : ℝ) / n) atTop (𝓝 1)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ H : BookGraph (4*m + 9) m (m + 4),
      (∀ i j, H.deg i = H.deg j) → m = 66) ∧
    (∀ m : ℕ, 1 ≤ m → m % 4 ≠ 1 ∨ IsSquare (m + 5) →
      ∀ H : BookGraph (4*m + 11) m (m + 5), (∀ i j, H.deg i = H.deg j) → False) ∧
    (∀ (m : ℕ) (H : BookGraph (4*m + 11) m (m + 5)), m = 20 ∨ m = 31 ∨ m = 44 →
      ∃ k : ℤ, H.T (2*(m : ℤ) + 4) = -2*k ∧ 4*k ≤ 4*(m : ℤ) + 11 ∧
        (m = 20 → 3 ≤ k ∧ k ≤ 9 ∧ k ≠ 6) ∧
        (m = 31 → 5 ≤ k ∧ k ≤ 12 ∧ (k ≤ 7 ∨ 10 ≤ k)) ∧
        (m = 44 → k = 1 ∨ 7 ≤ k ∧ k ≤ 14 ∧ (k ≤ 9 ∨ 13 ≤ k))) ∧
    (∀ (m : ℕ) (H : BookGraph (4*m + 13) m (m + 6)), m = 7 ∨ m = 9 ∨ m = 11 →
      let p := 2 * (m : ℤ) + 5
      (∀ i, -2 ≤ H.x p i ∧ H.x p i ≤ 0) ∧
      ((∃ c, H.x p c = 0 ∧ H.w c = 0 ∧ ∀ i, H.x p i = 0 → ∀ j, 2*H.E i j ≤ H.w i) ∨
        (m = 11 ∧ (∀ i, H.w i ≥ 2) ∧ (∀ i, H.x p i = -1 ∨ H.x p i = 0) ∧
          ((H.T p = -3 ∧ ∀ i, H.x p i = -1 → 4 ≤ H.w i) ∨
           (H.T p = -5 ∧ #{i | H.w i = 8} = 3 ∧ #{i | H.w i = 4} = 8 ∧
             ∑ i, H.x p i * H.R p i = 22))))) ∧
    (∀ k m : ℕ, 1 ≤ k → 1 ≤ m → Nat.Prime ((2^k)^2 + 1) →
      ∀ H : BookGraph (4*m + 2*(2^k) + 1) m (m + 2^k),
      (∀ v, H.deg v = 2*(m : ℤ) + 2^k) → 4*m = ((2^k)^2 + 1)^2 - (2^k + 1)^2) ∧
    (∀ d m : ℕ, 2 ≤ d → Even d → 1 ≤ m → ∀ H : BookGraph (4*m + 2*d + 1) m (m + d),
      (∀ v, H.deg v = 2*(m : ℤ) + d) →
      (∀ r : ℕ, 1 ≤ r → Nat.Prime (2*r + 1) → Nat.Prime (2*r^2 + 2*r + 1) →
        m = r*(d + r + 1) → d = 2*r^2 ∧ m = r*(2*r^2 + r + 1)) ∧
      (m = d + 2 → d = 2 ∧ m = 4) ∧
      (m = 2*d + 6 → d = 8 ∧ m = 22) ∧
      (m = 3*(d + 4) → (d = 18 ∧ m = 66) ∨ (d = 28 ∧ m = 96)) ∧
      (m = 4*(d + 5) → (d = 32 ∧ m = 148) ∨ (d = 114 ∧ m = 476))) ∧
    (∀ t m : ℕ, 2 ≤ t → 1 ≤ m → ∀ H : BookGraph (4*m + 6*t + 1) m (m + 3*t),
      (∀ v, H.deg v = 2*(m : ℤ) + 2*t) →
      (m = t + 6 → t ∈ ({5, 7, 10, 15, 25} : Finset ℕ)) ∧
      (m ≤ 12 → (t = 3 ∧ m = 2) ∨ (t = 5 ∧ m = 11))) ∧
    (∀ H : BookGraph 32 3 14,
      (∃ v, 11 ≤ H.deg v) ∧ (∀ v, H.deg v ≤ 18) ∧ ((∀ v, H.deg v ≤ 11) → ∀ v, 9 ≤ H.deg v)) ∧
    (∀ (N n : ℕ) (H : BookGraph N 2 n),
      (∑ v, ∑ u, ∑ w, H.A v u * H.A u w * H.A w v ≤ ∑ v, H.deg v) ∧
      ((N : ℤ) * (N - 1) * (N - (n : ℤ) - 1) ≤
        ∑ v, ((3 * (N : ℤ) - n - 1) * H.deg v - 3 * H.deg v ^ 2)) ∧
      (1 ≤ N → 12 * ((N : ℤ) - 1) * (N - (n : ℤ) - 1) ≤ (3 * (N : ℤ) - n - 1) ^ 2) ∧
      ∀ v, (∀ u, H.A v u = 1 → (H.inside v u).card ≤ 1) ∧
        H.deg v ≤ (n : ℤ) + 3 ∧
        (H.deg v = (n : ℤ) + 3 → (∀ u, H.A v u = 1 → (H.inside v u).card = 1) ∧ 2 ∣ n + 3) ∧
        (n + 5 ≤ N → H.deg v ≤ (n : ℤ) + 2)) ∧
    (∀ t : ℕ, 2 ≤ t → ∃ H : BookGraph (2*t + 1) 2 (2*t - 3),
      H.deg 0 = ↑(2*t - 3 : ℕ) + 3 ∧ H.deg 0 = 2 * (t : ℤ)) ∧
    (∀ M N n : ℕ, (BookGraph M 2 n → False) → ∀ (H : BookGraph N 2 (n + 1)) v,
      (N : ℤ) - M ≤ H.deg v) := by
  refine ⟨fun q hp hq => ⟨r_book_diagonal_paley_exact q hp hq, r_book_gap1_paley_exact q hp hq⟩,
    r_book_gap3_pow4_exact, r_book_1_1_exact, r_book_b1_exact, book_goodman_variance_bound,
    r_book_universal_explicit_le, ?_, r_book_4_6_exact, r_book_3_6_exact, r_book_5_8_exact,
    r_book_6_9_exact, all_gap_regular_density_one, gap4_regular_forces_m66, ?_,
    fun _ H => H.gap5_square_degree_loss, fun _ H => H.odd_gap_six_reduction,
    top_regular_fermat_prime_unique, ?_, ?_, ?_, ?_, book2_deg_eq_add_three_sharp_witness,
    fun _ _ _ => book2_min_deg_of_subproblem_unsat⟩
  · intro m hm
    exact ⟨r_book_diagonal_le m hm, r_book_gap1_le m hm, r_book_gap2_le m hm,
      r_book_general_gap_le_plus2 3 m hm (by omega), r_book_gap3_unconditional_le m hm,
      r_book_gap3_unconditional_forces_square m hm⟩
  · rintro m hm (hr | hs) H
    · exact gap5_regular_mod4_complete m hm hr H
    · exact H.gap5_regular_uniform hs
  · intro d m hd he hm H reg
    exact ⟨fun r hr hp hq => top_regular_prime_pair_unique r d m hr hd he hm hp hq H reg,
      top_regular_r1_unique_d2_m4 d m hd he hm H reg,
      top_regular_r2_unique_d8_m22 d m hd he hm H reg,
      top_regular_r3_classification d m hd he hm H reg,
      top_regular_r4_classification d m hd he hm H reg⟩
  · intro t m ht hm H reg
    exact ⟨bot_regular_r2_classification t m ht hm H reg,
      fun hu => bot_regular_m_le_12_forces t m ht hm hu H reg⟩
  · intro H
    obtain ⟨lo, hi, _⟩ := b314_max_deg_window H
    exact ⟨lo, hi, b314_d11_min_deg H⟩
  · intro N n H
    exact ⟨book2_red_triangles_le_deg_sum H, book2_goodman_deg_sum H,
      fun hN => book2_universal_quadratic_le hN H, fun v =>
      ⟨book2_red_nbhd_deg_le_one H v, book2_deg_le_add_three H v,
        book2_deg_eq_add_three_forces_matching H v,
        fun hN => book2_deg_le_add_two_of_ge_add_five H hN v⟩⟩
