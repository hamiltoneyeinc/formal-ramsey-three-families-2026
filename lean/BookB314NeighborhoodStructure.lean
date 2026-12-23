import UniversalRamsey
import BookGeneralBoundsAndExactTable

/-!
# Red neighbourhoods in book Ramsey colourings

A red neighbourhood has maximum internal degree two. For a blue pair in
this neighbourhood, the blue book bound controls both the overlap of its
internal red neighbourhoods and the number of common blue neighbours outside.
At the two largest possible red degrees this determines the local structure.
-/

open UniversalCompass Finset

variable {N n : ℕ}

namespace UniversalCompass.BookGraph

variable {m : ℕ} (G : BookGraph N m n)

/-- The red neighbourhood of a vertex. -/
def redNbrs (v : Fin N) := univ.filter fun u => G.A v u = 1

/-- The blue neighbourhood excludes the vertex itself. -/
def blueNbrs (v : Fin N) := univ.filter fun u => u ≠ v ∧ G.A v u = 0

/-- Red neighbours of `a` within the red neighbourhood of `v`. -/
def inside (v a : Fin N) := G.redNbrs v ∩ G.redNbrs a

end UniversalCompass.BookGraph

variable (G : BookGraph N 3 n) {v a b x : Fin N}

@[simp] private lemma mem_red : a ∈ G.redNbrs v ↔ G.A v a = 1 := by
  simp [BookGraph.redNbrs]

@[simp] private lemma mem_blue : x ∈ G.blueNbrs v ↔ x ≠ v ∧ G.A v x = 0 := by
  simp [BookGraph.blueNbrs]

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

private lemma colour_disjoint (v : Fin N) : Disjoint (G.redNbrs v) (G.blueNbrs v) := by
  simp [disjoint_left]
  grind

private lemma blue_card (v : Fin N) : (G.blueNbrs v).card + 1 + (G.redNbrs v).card = N := by
  have he : G.redNbrs v ∪ G.blueNbrs v = univ.erase v := by
    ext i
    by_cases h : i = v
    · simp [h, G.loopless]
    · simp [h, G.zero_one v i, or_comm]
  have hc := card_union_of_disjoint (colour_disjoint G v)
  rw [he, card_erase_of_mem (mem_univ _), card_fin] at hc
  have := v.isLt
  omega

private lemma inside_sum (v a : Fin N) :
    ((G.inside v a).card : ℤ) = ∑ w, G.A v w * G.A w a := by
  have he : G.inside v a = univ.filter fun w => G.A v w = 1 ∧ G.A w a = 1 := by
    ext w
    simp [G.symm a w]
  rw [he, ← sum_boole]
  refine sum_congr rfl fun w _ => ?_
  rcases G.zero_one v w with h | h <;> rcases G.zero_one w a with k | k <;> simp [h, k]

private lemma blue_pages (hab : a ≠ b) (e : G.A a b = 0) :
    (↑(G.blueNbrs a ∩ G.blueNbrs b).card : ℤ) ≤ n - 1 := by
  have h := G.blue_book a b hab e
  rw [sum_boole] at h
  have he : G.blueNbrs a ∩ G.blueNbrs b =
      univ.filter fun w => w ≠ a ∧ w ≠ b ∧ G.A a w = 0 ∧ G.A w b = 0 := by
    ext w
    simp [G.symm b w, and_assoc, and_left_comm]
  rw [he]
  exact h

/-- Every red neighbourhood has maximum internal degree at most two. -/
theorem book3_red_nbhd_deg_le_two (v u : Fin N) (e : G.A v u = 1) :
    (G.inside v u).card ≤ 2 := by
  have h := G.red_book v u (red_ne G e) e
  rw [← inside_sum] at h
  omega

/-- The number of ordered red triangles is at most twice the red degree sum. -/
theorem book3_red_triangles_le_two_deg_sum :
    ∑ v, ∑ u, ∑ w, G.A v u * G.A u w * G.A w v ≤ 2 * ∑ v, G.deg v := by
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [BookGraph.deg, mul_sum]
  refine sum_le_sum fun u _ => ?_
  simp only [mul_assoc, ← mul_sum]
  rcases G.zero_one v u with h | h
  · simp [h]
  · have e := (G.symm u v).trans h
    simpa [h] using G.red_book u v (red_ne G e) e

/-- Goodman's inequality in degree-sum form for a forbidden red three-page book. -/
theorem book3_goodman_deg_sum :
    (N : ℤ) * (N - 1) * (N - (n : ℤ) - 1) ≤
      ∑ v, ((3 * (N : ℤ) - n) * G.deg v - 3 * G.deg v ^ 2) := by
  have h := book_goodman_variance_bound _ _ _ G
  have hs (v) : (6 * G.deg v - 3 * ((N : ℤ) - 1) + ((n : ℤ) - (↑(3 : ℕ) : ℤ))) ^ 2 =
      (3 * (N : ℤ) - n) ^ 2 - 12 * ((3 * (N : ℤ) - n) * G.deg v - 3 * G.deg v ^ 2) := by
    push_cast
    ring
  simp only [hs, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, ← mul_sum] at h
  push_cast at h
  simp only [sum_sub_distrib, ← mul_sum]
  linarith only [h]

/-- The quadratic obstruction for positive order, including order one. -/
theorem book3_universal_quadratic_le (hN : 1 ≤ N) (G : BookGraph N 3 n) :
    3 * (N : ℤ) ^ 2 - (6 * (n : ℤ) + 24) * N + (12 * (n : ℤ) + 12 - (n : ℤ) ^ 2) ≤ 0 := by
  have h := book_goodman_variance_bound _ _ _ G
  have t := (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans h
  push_cast at t
  apply nonpos_of_mul_nonpos_right _ (show (0 : ℤ) < N by omega)
  linarith only [t]

theorem r_book_3_14_le_37 (G : BookGraph 37 3 14) : False := by
  have h := book3_universal_quadratic_le (by decide) G
  norm_num at h

theorem r_book_3_100_le_222 (G : BookGraph 222 3 100) : False := by
  have h := book3_universal_quadratic_le (by decide) G
  norm_num at h

/-! ## Counting blue pages at a pair of red neighbours -/

private lemma pair_bound (v : Fin N)
    (hab : a ≠ b) (e : G.A a b = 0) :
    (G.redNbrs v).card + (G.inside v a ∩ G.inside v b).card +
      (G.blueNbrs v ∩ (G.blueNbrs a ∩ G.blueNbrs b)).card ≤
    n + 1 + (G.inside v a).card + (G.inside v b).card := by
  let R := G.inside v a ∪ G.inside v b
  let B := G.blueNbrs a ∩ G.blueNbrs b
  have hc : G.redNbrs v ∪ (G.blueNbrs v ∩ B) ⊆ insert a (insert b (R ∪ B)) := by
    intro w hw
    rcases mem_union.mp hw with hr | ht
    · have h := (mem_red G).mp hr
      have := G.zero_one a w
      have := G.zero_one b w
      simp only [mem_insert, R, B, mem_union, mem_inter, mem_inside, mem_blue]
      grind
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_inter.mp ht).2))
  have hk := card_le_card hc
  rw [card_union_of_disjoint ((colour_disjoint G v).mono_right inter_subset_left)] at hk
  have h1 := card_insert_le a (insert b (R ∪ B))
  have h2 := card_insert_le b (R ∪ B)
  have h3 := card_union_le R B
  have h4 : R.card + (G.inside v a ∩ G.inside v b).card =
      (G.inside v a).card + (G.inside v b).card := card_union_add_card_inter _ _
  have h5 : (B.card : ℤ) ≤ n - 1 := blue_pages G hab e
  dsimp only [B] at hk h1 h2 h3 h5
  omega

private lemma overlap (v : Fin N)
    (hab : a ≠ b) (e : G.A a b = 0) :
    (G.redNbrs v).card + (G.inside v a ∩ G.inside v b).card ≤
      n + 1 + (G.inside v a).card + (G.inside v b).card :=
  (Nat.le_add_right _ _).trans (pair_bound G v hab e)

private lemma outside (ha : G.A v a = 1) (hb : G.A v b = 1)
    (hab : a ≠ b) (e : G.A a b = 0) (hx : x ∈ G.blueNbrs v)
    (hxa : G.A x a = 0) (hxb : G.A x b = 0) :
    (G.redNbrs v).card + (G.inside v a ∩ G.inside v b).card + 1 ≤
      n + 1 + (G.inside v a).card + (G.inside v b).card := by
  have h := (mem_blue G).mp hx
  have h₁ : x ≠ a := by rintro rfl; omega
  have h₂ : x ≠ b := by rintro rfl; omega
  have hm : x ∈ G.blueNbrs v ∩ (G.blueNbrs a ∩ G.blueNbrs b) := by
    simp [h, h₁, h₂, G.symm a x, G.symm b x, hxa, hxb]
  exact (Nat.add_le_add_left (card_pos.mpr ⟨_, hm⟩) _).trans (pair_bound G v hab e)

private lemma nonedge (ha : G.A v a = 1) (hd : 4 ≤ (G.redNbrs v).card) :
    ∃ b, G.A v b = 1 ∧ a ≠ b ∧ G.A a b = 0 := by
  have h := book3_red_nbhd_deg_le_two G v a ha
  have hi := card_insert_le a (G.inside v a)
  obtain ⟨b, hb, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a (G.inside v a)).card < (G.redNbrs v).card by omega)
  simp only [mem_insert, mem_inside, mem_red] at hb hn
  exact ⟨b, hb, Ne.symm (fun e => hn (.inl e)), (G.zero_one a b).resolve_right
    fun e => hn (.inr ⟨hb, e⟩)⟩

/-- A red vertex neighbourhood has at most five vertices beyond the blue book size. -/
theorem book3_deg_le_add_five (v : Fin N) : G.deg v ≤ (n : ℤ) + 5 := by
  rw [← red_card]
  by_contra! h
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (G.redNbrs v).card by omega)
  rw [mem_red] at ha
  obtain ⟨b, hb, hab, e⟩ := nonedge G ha (by omega)
  have := overlap G v hab e
  have := book3_red_nbhd_deg_le_two G v a ha
  have := book3_red_nbhd_deg_le_two G v b hb
  omega

private lemma common_pos {c : Fin N} (hc : G.A v c = 1)
    (h₁ : G.A c a = 1) (h₂ : G.A c b = 1) :
    1 ≤ (G.inside v a ∩ G.inside v b).card := by
  apply card_pos.mpr
  exact ⟨c, by simp [hc, G.symm a c, G.symm b c, h₁, h₂]⟩

private lemma unique_extra (ha : G.A v a = 1) (hb : G.A v b = 1) (e : G.A a b = 1)
    {y : Fin N} (hx : x ≠ v) (hy : y ≠ v) (hxa : G.A x a = 1) (hxb : G.A x b = 1)
    (hya : G.A y a = 1) (hyb : G.A y b = 1) : x = y := by
  have h := book3_red_nbhd_deg_le_two G a b e
  have hv : v ∈ G.inside a b := by simp [G.symm a v, G.symm b v, ha, hb]
  have hu : ((G.inside a b).erase v).card ≤ 1 := by rw [card_erase_of_mem hv]; omega
  exact card_le_one.mp hu x (by simp [hx, G.symm a x, G.symm b x, hxa, hxb])
    y (by simp [hy, G.symm a y, G.symm b y, hya, hyb])

/-! ## The extremal neighbourhood -/

private lemma closed_eq (hd : (G.redNbrs v).card = n + 5)
    (ha : G.A v a = 1) (hb : G.A v b = 1) (e : G.A a b = 1) :
    insert a (G.inside v a) = insert b (G.inside v b) := by
  ext c
  simp only [mem_insert, mem_inside]
  by_cases ca : c = a
  · simp [ca, ha, G.symm b a, e]
  by_cases cb : c = b
  · simp [cb, hb, e]
  simp only [ca, cb, false_or]
  have h (i j : Fin N) (hi : G.A v i = 1) (hj : G.A v j = 1) (hij : G.A i j = 1) (hcj : c ≠ j)
      (hc : G.A v c = 1) (hic : G.A i c = 1) : G.A j c = 1 := by
    apply (G.zero_one j c).resolve_left
    intro he
    have := overlap G v hcj.symm he
    have := common_pos G hi hij hic
    have := book3_red_nbhd_deg_le_two G v j hj
    have := book3_red_nbhd_deg_le_two G v c hc
    omega
  exact ⟨fun ⟨hc, hac⟩ => ⟨hc, h a b ha hb e cb hc hac⟩,
    fun ⟨hc, hbc⟩ => ⟨hc, h b a hb ha ((G.symm b a).trans e) ca hc hbc⟩⟩

/-- At degree `n + 5` the red neighbourhood partitions into triangles. -/
theorem book3_deg_eq_add_five_forces_disjoint_triangles (v : Fin N)
    (hd : G.deg v = (n : ℤ) + 5) :
    (∀ a, G.A v a = 1 → (G.inside v a).card = 2) ∧
    (∀ a, G.A v a = 1 → ∀ b ∈ G.inside v a, ∀ c ∈ G.inside v a,
      b ≠ c → G.A b c = 1) ∧ 3 ∣ n + 5 := by
  have hc : (G.redNbrs v).card = n + 5 := by rw [← red_card] at hd; omega
  have reg (a) (ha : G.A v a = 1) : (G.inside v a).card = 2 := by
    obtain ⟨b, hb, hab, e⟩ := nonedge G ha (by omega)
    have := overlap G v hab e
    have := book3_red_nbhd_deg_le_two G v a ha
    have := book3_red_nbhd_deg_le_two G v b hb
    omega
  refine ⟨reg, ?_, ?_⟩
  · intro a ha b hb c ht hbc
    obtain ⟨hb, hab⟩ := (mem_inside G).mp hb
    have hm : c ∈ insert b (G.inside v b) := by
      rw [← closed_eq G hc ha hb hab]
      exact mem_insert_of_mem ht
    exact ((mem_inside G).mp ((mem_insert.mp hm).resolve_left hbc.symm)).2
  · let f (a) := insert a (G.inside v a)
    rw [← hc, card_eq_sum_card_fiberwise (f := f) (t := (G.redNbrs v).image f)
      (fun a ha => mem_image_of_mem f ha)]
    apply dvd_sum
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    have he : ((G.redNbrs v).filter fun b => f b = f a) = f a := by
      ext b
      rw [mem_filter]
      constructor
      · rintro ⟨_, h⟩
        rw [← h]
        exact mem_insert_self _ _
      · intro h
        rcases mem_insert.mp h with rfl | hb
        · exact ⟨ha, rfl⟩
        obtain ⟨hv, e⟩ := (mem_inside G).mp hb
        exact ⟨(mem_red G).mpr hv, (closed_eq G hc ((mem_red G).mp ha) hv e).symm⟩
    rw [he, show f a = insert a (G.inside v a) from rfl, card_insert_of_notMem
      (by simp [G.loopless]), reg a ((mem_red G).mp ha)]

private lemma two_nbrs (h : (G.inside v a).card = 2) :
    ∃ b c, b ≠ c ∧ b ∈ G.inside v a ∧ c ∈ G.inside v a := by
  obtain ⟨b, c, hbc, he⟩ := card_eq_two.mp h
  exact ⟨b, c, hbc, by simp [he], by simp [he]⟩

/-- An additional vertex rules out the extremal neighbourhood. -/
theorem book3_deg_le_add_four_of_ge_add_seven (hN : n + 7 ≤ N) (v : Fin N) :
    G.deg v ≤ (n : ℤ) + 4 := by
  by_contra! h
  have hd : G.deg v = (n : ℤ) + 5 := by have := book3_deg_le_add_five G v; omega
  obtain ⟨reg, tri, _⟩ := book3_deg_eq_add_five_forces_disjoint_triangles G v hd
  have hc : (G.redNbrs v).card = n + 5 := by rw [← red_card] at hd; omega
  obtain ⟨x, hx⟩ := card_pos.mp
    (show 0 < (G.blueNbrs v).card by have := blue_card G v; omega)
  obtain ⟨hxv, hvx⟩ := (mem_blue G).mp hx
  have miss (a) (ha : G.A v a = 1) :
      ∃ b ∈ insert a (G.inside v a), G.A x b = 0 := by
    by_contra! hmiss
    have allRed (b) (hb : b ∈ insert a (G.inside v a)) :=
      (G.zero_one x b).resolve_left (hmiss b hb)
    obtain ⟨b, c, hbc, hb, ht⟩ := two_nbrs G (reg a ha)
    have e := tri a ha b hb c ht hbc
    obtain ⟨hvb, hab⟩ := (mem_inside G).mp hb
    obtain ⟨hvc, hac⟩ := (mem_inside G).mp ht
    have eq := unique_extra G hvb hvc e hxv (red_ne G ha).symm
      (allRed b (mem_insert_of_mem hb)) (allRed c (mem_insert_of_mem ht)) hab hac
    rw [eq, ha] at hvx
    contradiction
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (G.redNbrs v).card by omega)
  obtain ⟨a, ha, hxa⟩ := miss u ((mem_red G).mp hu)
  have hva : G.A v a = 1 := by simp only [mem_insert, mem_inside, mem_red] at ha hu; grind
  obtain ⟨b, hb, hab, e⟩ := nonedge G hva (by omega)
  obtain ⟨c, ht, hxc⟩ := miss b hb
  have hvc : G.A v c = 1 := by simp only [mem_insert, mem_inside] at ht; grind
  have he : insert c (G.inside v c) = insert b (G.inside v b) := by
    rcases mem_insert.mp ht with rfl | hbc
    · rfl
    · exact (closed_eq G hc hb hvc ((mem_inside G).mp hbc).2).symm
  have hn : a ∉ insert c (G.inside v c) := by rw [he]; simp [hab, G.symm b a, e]
  simp only [mem_insert, mem_inside, hva, G.symm c a, true_and, not_or] at hn
  have := outside G hva hvc hn.1 ((G.zero_one a c).resolve_right hn.2) hx hxa hxc
  have := reg a hva
  have := reg c hvc
  omega

/-! ## The join of a single vertex and disjoint triangles -/

namespace TriangleJoin

variable {t : ℕ}

private def index (i : Fin (3 * t + 1)) := (i.val - 1) / 3

private def block (t k : ℕ) :=
  univ.filter fun i : Fin (3 * t + 1) => i ≠ 0 ∧ index i = k

private lemma block_card {k : ℕ} (hk : k < t) : (block t k).card = 3 := by
  refine Eq.trans ?_ (card_fin 3)
  symm
  refine card_bij (fun i _ => ⟨3 * k + i.val + 1, by omega⟩) ?_ ?_ ?_
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold index
    rw [ne_eq, ← Fin.val_eq_zero_iff]
    change (3 * k + i.val + 1 ≠ 0) ∧ (3 * k + i.val + 1 - 1) / 3 = k
    omega
  · intro i _ j _ he
    have := congrArg Fin.val he
    simp only at this
    omega
  · intro i hi
    obtain ⟨_, hn, he⟩ := mem_filter.mp hi
    unfold index at he
    rw [ne_eq, ← Fin.val_eq_zero_iff] at hn
    exact ⟨⟨(i.val - 1) % 3, by omega⟩, mem_univ _, Fin.ext (by simp only; omega)⟩

private def edge (i j : Fin (3 * t + 1)) : ℤ :=
  if i ≠ j ∧ (i = 0 ∨ j = 0 ∨ index i = index j) then 1 else 0

private lemma red (i j : Fin (3 * t + 1)) (h : edge i j = 1) :
    ∑ w, edge i w * edge w j ≤ (↑(3 : ℕ) : ℤ) - 1 := by
  simp [edge] at h
  obtain ⟨k, hk, hi, hj⟩ : ∃ k < t, (i = 0 ∨ index i = k) ∧ (j = 0 ∨ index j = k) := by
    by_cases hz : i = 0
    · exact ⟨index j, by unfold index; omega, .inl hz, .inr rfl⟩
    · exact ⟨index i, by unfold index; omega, .inr rfl, by grind⟩
  let S := insert (0 : Fin (3 * t + 1)) (block t k)
  have hc : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem (by simp [block]), block_card hk]
  have sub : ({i, j} : Finset _) ⊆ S := by
    simp [S, block]
    grind
  have hd : (S \ {i, j}).card = 2 := by
    rw [card_sdiff_of_subset sub, hc, card_pair h.1]
  calc
    _ ≤ ∑ w, if w ∈ S \ {i, j} then (1 : ℤ) else 0 := by
      refine sum_le_sum fun w _ => ?_
      simp only [edge, S, block, mem_sdiff, mem_insert, mem_singleton, mem_filter, mem_univ]
      split_ifs <;> first | decide | grind
    _ = _ := by rw [sum_boole, filter_mem_eq_inter, univ_inter, hd]; norm_num

private lemma blue (ht : 2 ≤ t) (i j : Fin (3 * t + 1)) (hne : i ≠ j) (e : edge i j = 0) :
    (∑ w, if w ≠ i ∧ w ≠ j ∧ edge i w = 0 ∧ edge w j = 0 then (1 : ℤ) else 0) ≤
      ↑(3 * t - 5 : ℕ) - 1 := by
  simp [edge, hne] at e
  have hi : index i < t := by unfold index; omega
  have hj : index j < t := by unfold index; omega
  have hd : Disjoint (block t (index i)) (block t (index j)) := by
    simp only [disjoint_left, block, mem_filter]
    grind
  let S := insert (0 : Fin (3 * t + 1)) (block t (index i) ∪ block t (index j))
  have hc : S.card = 7 := by
    unfold S
    rw [card_insert_of_notMem (by simp [block]), card_union_of_disjoint hd,
      block_card hi, block_card hj]
  rw [sum_boole]
  have hl : (univ \ S).card = 3 * t + 1 - 7 := by
    rw [card_sdiff_of_subset (subset_univ _), card_fin, hc]
  refine le_trans (Int.ofNat_le.mpr (card_le_card (t := univ \ S) ?_)) (by omega)
  intro w hw
  simp only [mem_filter, edge, ite_eq_right_iff] at hw
  simp only [mem_sdiff, S, mem_insert, mem_union, block, mem_filter, mem_univ]
  grind

/-- The nonzero vertices are grouped into consecutive triples. -/
private def graph (t : ℕ) (ht : 2 ≤ t) : BookGraph (3 * t + 1) 3 (3 * t - 5) where
  A := edge
  symm i j := by simp only [edge]; split_ifs <;> grind
  loopless i := by simp [edge]
  zero_one i j := by unfold edge; split <;> simp
  red_book i j _ := red i j
  blue_book := blue ht

end TriangleJoin

/-- For every `t ≥ 2` the join of a hub and `t` disjoint triangles attains the bound. -/
theorem book3_deg_eq_add_five_sharp_witness (t : ℕ) (ht : 2 ≤ t) :
    ∃ H : BookGraph (3 * t + 1) 3 (3 * t - 5),
      H.deg 0 = ↑(3 * t - 5 : ℕ) + 5 ∧ H.deg 0 = 3 * (t : ℤ) := by
  refine ⟨TriangleJoin.graph t ht, ?_⟩
  have h (i : Fin (3 * t)) : 0 ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp [BookGraph.deg, TriangleJoin.graph, Fin.sum_univ_succ, TriangleJoin.edge, h]
  omega

/-! ## Neighbourhoods of size `n + 4` -/

/-- The only possible path component is a single edge, and no four-cycle occurs. -/
theorem book3_deg_eq_add_four_structure (v : Fin N) (hd : G.deg v = (n : ℤ) + 4) :
    (∀ a, G.A v a = 1 → (G.inside v a).card = 1 ∨ (G.inside v a).card = 2) ∧
    (∀ a b, G.A v a = 1 → G.A v b = 1 → a ≠ b →
      (G.inside v a).card = 1 → (G.inside v b).card = 1 → G.A a b = 1) ∧
    (∀ a b, G.A v a = 1 → G.A v b = 1 → a ≠ b → G.A a b = 0 →
      (G.inside v a ∩ G.inside v b).card ≤ 1) := by
  rw [← red_card] at hd
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hab, e⟩ := nonedge G ha (by omega)
    have := overlap G v hab e
    have := book3_red_nbhd_deg_le_two G v a ha
    have := book3_red_nbhd_deg_le_two G v b hb
    omega
  · intro a b _ _ hab da db
    exact (G.zero_one a b).resolve_left fun e => by have := overlap G v hab e; omega
  · intro a b ha hb hab e
    have := overlap G v hab e
    have := book3_red_nbhd_deg_le_two G v a ha
    have := book3_red_nbhd_deg_le_two G v b hb
    omega

private lemma leaf_pair (hd : (G.redNbrs v).card = n + 4) (ha : G.A v a = 1)
    (da : (G.inside v a).card = 1) :
    ∃ b, G.A v b = 1 ∧ G.A a b = 1 ∧ (G.inside v b).card = 1 := by
  obtain ⟨b, he⟩ := card_eq_one.mp da
  have hb : b ∈ G.inside v a := by simp [he]
  obtain ⟨hv, e⟩ := (mem_inside G).mp hb
  refine ⟨b, hv, e, card_eq_one.mpr ⟨a, ?_⟩⟩
  ext c
  rw [mem_singleton]
  constructor
  · intro hc
    obtain ⟨hw, f⟩ := (mem_inside G).mp hc
    by_contra hne
    have hn : G.A a c = 0 := by
      apply (G.zero_one a c).resolve_right
      intro hac
      have hm := (mem_inside G).mpr ⟨hw, hac⟩
      rw [he, mem_singleton] at hm
      exact red_ne G f hm.symm
    have := common_pos G hv ((G.symm b a).trans e) f
    have := overlap G v (Ne.symm hne) hn
    have := book3_red_nbhd_deg_le_two G v c hw
    omega
  · rintro rfl
    simp [ha, G.symm b c, e]

/-- If one outside vertex misses a leaf in red, it sees the remaining components
entirely in red. The other outside vertex must see a red neighbour of each
vertex there in red, forcing a third common neighbour on a red edge. -/
private lemma leaf_red (hd : (G.redNbrs v).card = n + 4)
    (ha : G.A v a = 1) (da : (G.inside v a).card = 1)
    {y : Fin N} (hx : x ∈ G.blueNbrs v) (hy : y ∈ G.blueNbrs v) (hne : x ≠ y) :
    G.A x a = 1 := by
  apply (G.zero_one x a).resolve_left
  intro hxa
  obtain ⟨hxv, hvx⟩ := (mem_blue G).mp hx
  have hyv := ((mem_blue G).mp hy).1
  let S (u) := G.A v u = 1 ∧ a ≠ u ∧ G.A a u = 0
  have full (u) (hu : S u) : G.A x u = 1 := by
    refine (G.zero_one x u).resolve_left fun h => ?_
    have := outside G ha hu.1 hu.2.1 hu.2.2 hx hxa h
    have := book3_red_nbhd_deg_le_two G v u hu.1
    omega
  have step (u) (hu : S u) (p) (hp : p ∈ G.inside v u) : S p := by
    obtain ⟨hv, e⟩ := (mem_inside G).mp hp
    refine ⟨hv, ?_, (G.zero_one a p).resolve_right fun f => ?_⟩
    · rintro rfl
      exact zero_ne_one (hu.2.2.symm.trans ((G.symm a u).trans e))
    · have := common_pos G hv ((G.symm p a).trans f) ((G.symm p u).trans e)
      have := overlap G v hu.2.1 hu.2.2
      have := book3_red_nbhd_deg_le_two G v u hu.1
      omega
  have nextRed (u) (hu : S u) : ∃ p, S p ∧ G.A u p = 1 ∧ G.A y p = 1 := by
    have d : (G.inside v u).card = 2 := by
      have := overlap G v hu.2.1 hu.2.2
      have := book3_red_nbhd_deg_le_two G v u hu.1
      omega
    obtain ⟨p, q, hpq, hp, hq⟩ := two_nbrs G d
    have sp := step u hu p hp
    have sq := step u hu q hq
    have up := ((mem_inside G).mp hp).2
    have uq := ((mem_inside G).mp hq).2
    rcases G.zero_one y p with yp | yp
    · rcases G.zero_one y q with yq | yq
      · rcases G.zero_one p q with edge | edge
        · have := outside G sp.1 sq.1 hpq edge hy yp yq
          have := common_pos G hu.1 up uq
          have := book3_red_nbhd_deg_le_two G v p sp.1
          have := book3_red_nbhd_deg_le_two G v q sq.1
          omega
        · have eq := unique_extra G sp.1 sq.1 edge hxv (red_ne G hu.1).symm
            (full p sp) (full q sq) up uq
          rw [eq, hu.1] at hvx
          contradiction
      · exact ⟨q, sq, uq, yq⟩
    · exact ⟨p, sp, up, yp⟩
  obtain ⟨u, hv, hne', hu⟩ := nonedge G ha (by omega)
  obtain ⟨p, sp, _, yp⟩ := nextRed u ⟨hv, hne', hu⟩
  obtain ⟨q, sq, pq, yq⟩ := nextRed p sp
  exact hne (unique_extra G sp.1 sq.1 pq hxv hyv (full p sp) (full q sq) yp yq)

/-- Two vertices outside the closed red neighbourhood suffice for two-regularity. -/
theorem book3_deg_eq_add_four_two_regular_of_ge_add_seven (hN : n + 7 ≤ N)
    (v : Fin N) (hd : G.deg v = (n : ℤ) + 4) :
    ∀ a, G.A v a = 1 → (G.inside v a).card = 2 := by
  intro a ha
  refine ((book3_deg_eq_add_four_structure G v hd).1 a ha).resolve_left fun da => ?_
  have hc : (G.redNbrs v).card = n + 4 := by rw [← red_card] at hd; omega
  obtain ⟨b, hb, e, db⟩ := leaf_pair G hc ha da
  have hh : ¬(G.blueNbrs v).card ≤ 1 := by have := blue_card G v; omega
  rw [card_le_one] at hh
  push Not at hh
  obtain ⟨x, hx, y, hy, hxy⟩ := hh
  exact hxy (unique_extra G ha hb e ((mem_blue G).mp hx).1 ((mem_blue G).mp hy).1
    (leaf_red G hc ha da hx hy hxy) (leaf_red G hc hb db hx hy hxy)
    (leaf_red G hc ha da hy hx hxy.symm) (leaf_red G hc hb db hy hx hxy.symm))

theorem book3_deg_eq_add_four_two_regular_of_ge_add_nine (hN : n + 9 ≤ N)
    (v : Fin N) (hd : G.deg v = (n : ℤ) + 4) :
    ∀ a, G.A v a = 1 → (G.inside v a).card = 2 :=
  book3_deg_eq_add_four_two_regular_of_ge_add_seven G (by omega) v hd

/-- Sharpness at `n = 3`. Join two independent vertices to the disjoint union
of an edge and a five-cycle. -/
theorem book3_deg_eq_add_four_leaf_witness :
    ∃ H : BookGraph 9 3 3, H.deg 0 = 7 ∧ H.A 0 2 = 1 ∧ (H.inside 0 2).card = 1 := by
  let A (i j : Fin 9) : ℤ :=
    if (i.val < 2) ≠ (j.val < 2) ∨
       (2 ≤ i.val ∧ i.val < 4 ∧ 2 ≤ j.val ∧ j.val < 4 ∧ i ≠ j) ∨
       (4 ≤ i.val ∧ 4 ≤ j.val ∧ ((i.val + 1) % 5 = j.val % 5 ∨
         (j.val + 1) % 5 = i.val % 5)) then 1 else 0
  refine ⟨⟨A, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> unfold A <;> decide +kernel

/-! ## Induction on the blue book size -/

private lemma blue_order (v : Fin N) :
    (G.blueNbrs v).card = N - 1 - (G.deg v).toNat := by
  have := blue_card G v
  rw [← red_card]
  omega

/-- The colouring induced by the blue neighbours of `v`, in increasing vertex order.
The vertex `v` itself supplies one more blue page at every blue edge of this colouring. -/
def book3_blue_nbhd_subproblem (H : BookGraph N 3 (n + 1)) (v : Fin N) :
    BookGraph (N - 1 - (H.deg v).toNat) 3 n := by
  have hc := blue_order H v
  let e := ((H.blueNbrs v).orderEmbOfFin hc).toEmbedding
  have em (i) : e i ≠ v ∧ H.A v (e i) = 0 :=
    (mem_blue H).mp (orderEmbOfFin_mem _ hc i)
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
theorem book3_blue_nbhd_subproblem_induced (H : BookGraph N 3 (n + 1)) (v : Fin N) :
    ∃ e : Fin (N - 1 - (H.deg v).toNat) ↪ Fin N, univ.map e = H.blueNbrs v ∧
      ∀ i j, (book3_blue_nbhd_subproblem H v).A i j = H.A (e i) (e j) := by
  have hc := blue_order H v
  exact ⟨_, map_orderEmbOfFin_univ _ hc, fun _ _ => rfl⟩

/-- An upper bound for the smaller book gives a minimum red degree. -/
theorem book3_min_deg_of_subproblem_unsat {M : ℕ} (h : BookGraph M 3 n → False)
    (H : BookGraph N 3 (n + 1)) (v : Fin N) : (N : ℤ) - M ≤ H.deg v := by
  have hc := red_card H v
  by_contra! hlt
  exact h ((book3_blue_nbhd_subproblem H v).restrict (by omega))

theorem book3_7_min_deg (N : ℕ) (H : BookGraph N 3 7) (v : Fin N) :
    (N : ℤ) - 19 ≤ H.deg v :=
  book3_min_deg_of_subproblem_unsat r_book_3_6_le_19 H v

/-! ## The maximum-degree window at order 32 -/

section Order32

variable (H : BookGraph 32 3 14)

/-- The integer secant through degrees ten and eleven bounds the total deficit. -/
private lemma total_deficit : -20 ≤ H.T 11 := by
  have hw : 0 ≤ H.W := sum_nonneg fun i _ => H.w_nonneg i
  rw [H.compass_global 11] at hw
  norm_num [BookGraph.cC, BookGraph.LC, BookGraph.hC, BookGraph.aC, BookGraph.bC] at hw
  have hq : 0 ≤ H.T 11 + H.Q 11 := by
    unfold BookGraph.T BookGraph.Q
    rw [← sum_add_distrib]
    apply sum_nonneg
    intro i _
    rcases le_or_gt 0 (H.x 11 i) with h | h
    · exact add_nonneg h (sq_nonneg _)
    · have h' : H.x 11 i + 1 ≤ 0 := by omega
      nlinarith only [mul_nonneg_of_nonpos_of_nonpos h.le h']
  omega

/-- At maximum degree eleven the row inequalities force minimum degree at least nine. -/
theorem b314_d11_min_deg (hh : ∀ i, H.deg i ≤ 11) (i : Fin 32) : 9 ≤ H.deg i := by
  have ht := total_deficit H
  have hs : H.T 11 ≤ H.S 11 i + H.x 11 i := by
    have h (j : Fin 32) (_ : j ∈ univ) :
        H.x 11 j ≤ H.A i j * H.x 11 j + if j = i then H.x 11 i else 0 := by
      by_cases he : j = i
      · simp [he, H.loopless]
      rcases H.zero_one i j with e | e <;> simp [e, he, BookGraph.x, hh j]
    simpa only [BookGraph.T, BookGraph.S, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      using sum_le_sum h
  have hw := H.w_nonneg i
  rw [H.compass_row 11] at hw
  norm_num [BookGraph.cC, BookGraph.LC, BookGraph.hC, BookGraph.aC, BookGraph.bC] at hw
  by_contra! h
  have hx : H.x 11 i ≤ -3 := by unfold BookGraph.x; omega
  nlinarith only [hw, ht, hs, hx, sq_nonneg (H.x 11 i + 3)]

private lemma count_eleven (hh : ∀ i, H.deg i ≤ 11) :
    12 ≤ (univ.filter fun i => H.deg i = 11).card := by
  have h (i : Fin 32) (_ : i ∈ univ) :
      H.x 11 i + 1 ≤ if H.deg i = 11 then (1 : ℤ) else 0 := by
    have := hh i
    unfold BookGraph.x
    split <;> omega
  have hs := sum_le_sum h
  rw [sum_add_distrib, sum_boole, sum_const, card_fin, nsmul_eq_mul] at hs
  have ht := total_deficit H
  unfold BookGraph.T at ht
  omega

/-- The maximum red degree is between eleven and eighteen. At the upper endpoint
the neighbourhood is two-regular without four-cycles. At the lower endpoint
the degree deficits have sum at most 384 and at least twelve vertices attain eleven. -/
theorem b314_max_deg_window :
    (∃ v, 11 ≤ H.deg v) ∧ (∀ v, H.deg v ≤ 18) ∧
    (∀ v, H.deg v = 18 →
      (∀ a, H.A v a = 1 → (H.inside v a).card = 2) ∧
      (∀ a b, H.A v a = 1 → H.A v b = 1 → a ≠ b → H.A a b = 0 →
        (H.inside v a ∩ H.inside v b).card ≤ 1)) ∧
    ((∀ v, H.deg v ≤ 11) →
      (∑ v, (539 - (82 * H.deg v - 3 * H.deg v ^ 2))) ≤ 384 ∧
      (∀ v, 3 ≤ H.deg v) ∧ 12 ≤ (univ.filter fun v => H.deg v = 11).card) := by
  refine ⟨?_, fun v => book3_deg_le_add_four_of_ge_add_seven H (by decide) v, ?_, ?_⟩
  · by_contra! h
    have hc := count_eleven H fun i => (h i).le
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 12) hc)
    exact (h i).ne (mem_filter.mp hi).2
  · intro v hd
    exact ⟨book3_deg_eq_add_four_two_regular_of_ge_add_seven H (by decide) v hd,
      (book3_deg_eq_add_four_structure H v hd).2.2⟩
  · intro hh
    refine ⟨?_, fun i => le_trans (by decide : (3 : ℤ) ≤ 9) (b314_d11_min_deg H hh i),
      count_eleven H hh⟩
    have hg := book3_goodman_deg_sum H
    norm_num [sum_sub_distrib] at hg ⊢
    omega

end Order32
