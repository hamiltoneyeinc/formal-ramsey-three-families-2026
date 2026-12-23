import UniversalRamsey
import BookSRGAndVarianceBounds
import BookPaleyExactFamilies

/-!
# Triangle-free graphs and book Ramsey numbers

The absence of a closed walk of length three excludes loops as well as triangles.
For the bipartition it suffices to exclude closed walks of length five and
triples of pairwise disjoint neighborhoods.
-/

open Finset UniversalCompass

section TriangleFree

variable {N : ℕ} (adj : Fin N → Fin N → Prop) [DecidableRel adj]
  (symm : ∀ ⦃u v⦄, adj u v → adj v u)
  (triangle_free : ∀ ⦃u v w⦄, adj u v → adj v w → ¬ adj w u)
include symm triangle_free

/-- Mantel (1907). Split the degree sum at a neighborhood of maximum size. -/
theorem mantel_triangle_free :
    2 * ∑ v : Fin N, (univ.filter (adj v)).card ≤ N ^ 2 := by
  obtain h | h := isEmpty_or_nonempty (Fin N)
  · simp
  let d (v) := (univ.filter (adj v)).card
  obtain ⟨x, _, hx⟩ := exists_max_image univ d univ_nonempty
  let S := univ.filter (adj x)
  have hS (v) (hv : v ∈ S) : d v ≤ #Sᶜ := by
    apply card_le_card
    intro w hw
    exact mem_compl.mpr fun h =>
      triangle_free (mem_filter.mp hv).2 (mem_filter.mp hw).2 (symm (mem_filter.mp h).2)
  have ht := add_le_add (sum_le_card_nsmul S d _ hS)
    (sum_le_card_nsmul Sᶜ d #S fun v _ => hx v (mem_univ v))
  rw [sum_add_sum_compl, smul_eq_mul, smul_eq_mul] at ht
  have hsq := four_mul_le_sq_add #S #Sᶜ
  rw [card_add_card_compl, Fintype.card_fin] at hsq
  change 2 * ∑ v, d v ≤ N ^ 2
  linarith only [ht, hsq]

/-- Andrásfai–Erdős–Sós (1974), the triangle-free case. -/
theorem andrasfai_erdos_sos
    (hdeg : ∀ v, 2 * N < 5 * (univ.filter (adj v)).card) :
    ∃ A : Finset (Fin N), ∀ u v, adj u v → (u ∈ A ↔ v ∉ A) := by
  classical
  obtain h | hx := isEmpty_or_nonempty (Fin N)
  · exact ⟨∅, fun u => isEmptyElim u⟩
  obtain ⟨x⟩ := hx
  let e (v w) := if adj v w then 1 else 0
  have hd (v) : 2 * N < 5 * ∑ w, e v w := by
    simpa only [card_filter] using hdeg v
  let meet (u v) := ∃ w, adj u w ∧ adj v w
  have pair {u v} (h : ¬ meet u v) (w) : e u w + e v w ≤ 1 := by
    by_cases hw : adj u w
    · have hv : ¬ adj v w := fun hv => h ⟨w, hw, hv⟩
      simp [e, hw, hv]
    · simp [e, hw]
      split <;> decide
  have edge {u v} (h : adj u v) := pair (u := u) (v := v)
    (fun ⟨_, hu, hv⟩ => triangle_free h hv (symm hu))
  refine ⟨univ.filter (meet x), fun u v huv => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, hxa, hua⟩ ⟨b, hxb, hvb⟩
    -- At most two incidences per vertex with the walk x, a, u, v, b, x.
    have bound := sum_le_card_nsmul univ
      (fun w => e x w + e a w + e u w + e v w + e b w) 2 (by
        intro w _
        have := edge hxa w
        have := edge hua w
        have := edge huv w
        have := edge hvb w
        have := edge hxb w
        omega)
    simp only [sum_add_distrib, card_univ, Fintype.card_fin, smul_eq_mul] at bound
    linarith only [bound, hd x, hd a, hd u, hd v, hd b]
  · intro hv
    by_contra hu
    -- Three pairwise disjoint neighborhoods would have total size above N.
    have bound := sum_le_card_nsmul univ (fun w => e x w + e u w + e v w) 1 (by
      intro w _
      have := pair hu w
      have := pair hv w
      have := edge huv w
      omega)
    simp only [sum_add_distrib, card_univ, Fintype.card_fin, smul_eq_mul] at bound
    linarith only [bound, hd x, hd u, hd v]

end TriangleFree

/-- An avoiding coloring at order r − 1 and impossibility at order r. -/
abbrev IsExactBook (m n r : ℕ) : Prop :=
  Nonempty (BookGraph (r - 1) m n) ∧ (BookGraph r m n → False)

theorem r_book_general_bipartite_ge (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nonempty (BookGraph (2 * n + 2) m n) := by
  obtain ⟨G⟩ := r_book_b1_bipartite_ge n hn
  exact ⟨{ G with red_book := fun i j h e => (G.red_book i j h e).trans (by omega) }⟩

section RedNeighborhoods

variable {n : ℕ} (G : BookGraph (2 * n + 3) 1 n)

private def red (x : Fin (2 * n + 3)) := univ.filter fun y => G.A x y = 1

private theorem reverse_red {x y} (h : y ∈ red G x) : x ∈ red G y :=
  mem_filter.mpr ⟨mem_univ _, (G.symm y x).trans (mem_filter.mp h).2⟩

private theorem red_disjoint {x y} (h : y ∈ red G x) : Disjoint (red G x) (red G y) := by
  have hxy := (mem_filter.mp h).2
  have hne : x ≠ y := by rintro rfl; rw [G.loopless] at hxy; contradiction
  refine disjoint_left.mpr fun z hx hy => ?_
  have hle := single_le_sum (f := fun k => G.A x k * G.A k y)
    (fun k _ => mul_nonneg (by have := G.zero_one x k; omega)
      (by have := G.zero_one k y; omega)) (mem_univ z)
  rw [(mem_filter.mp hx).2, (mem_filter.mp (reverse_red G hy)).2] at hle
  have := G.red_book x y hne hxy
  omega

-- A blue edge leaves at most n − 1 other vertices outside both red neighborhoods.
private theorem red_union {x y} (hne : x ≠ y) (h : y ∉ red G x) :
    n + 2 ≤ #(red G x ∪ red G y) := by
  have hxy := (G.zero_one x y).resolve_right fun he => h (mem_filter.mpr ⟨mem_univ _, he⟩)
  have hb := G.blue_book x y hne hxy
  rw [sum_boole] at hb
  let U := red G x ∪ red G y
  have hsub : (insert x (insert y U))ᶜ ⊆
      univ.filter fun z => z ≠ x ∧ z ≠ y ∧ G.A x z = 0 ∧ G.A z y = 0 := by
    intro z hz
    simp only [mem_compl, mem_insert, U, mem_union, red, mem_filter, mem_univ,
      true_and, not_or] at hz
    exact mem_filter.mpr ⟨mem_univ _, hz.1, hz.2.1, (G.zero_one x z).resolve_right hz.2.2.1,
      (G.symm z y).trans ((G.zero_one y z).resolve_right hz.2.2.2)⟩
  have hcard := card_add_card_compl (insert x (insert y U))
  rw [Fintype.card_fin] at hcard
  have := card_le_card hsub
  have := card_insert_le x (insert y U)
  have := card_insert_le y U
  change n + 2 ≤ #U
  omega

-- Opposite pairs on a red quadrilateral would give disjoint unions of size ≥ n + 2.
private theorem unique_center {x a b y} (ha : a ∈ red G x) (hb : b ∈ red G x)
    (hab : a ≠ b) (hya : y ∈ red G a) (hyb : y ∈ red G b) : y = x := by
  by_contra hy
  have h₁ := red_union G (Ne.symm hy) (disjoint_left.mp (red_disjoint G ha) · hya)
  have h₂ := red_union G hab (disjoint_left.mp (red_disjoint G ha) hb)
  have hd : Disjoint (red G x ∪ red G y) (red G a ∪ red G b) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨red_disjoint G ha, red_disjoint G hb⟩,
      ⟨(red_disjoint G hya).symm, (red_disjoint G hyb).symm⟩⟩
  have := card_le_univ ((red G x ∪ red G y) ∪ (red G a ∪ red G b))
  rw [card_union_of_disjoint hd, Fintype.card_fin] at this
  omega

-- Two disjoint pairs of neighbors would cover all vertices, yet miss every neighbor of x.
private theorem red_degree_le_three (x) : #(red G x) ≤ 3 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ := three_lt_card.mp h
  let S := red G a ∪ red G b
  let T := red G c ∪ red G d
  have hs : n + 2 ≤ #S := red_union G hab (disjoint_left.mp (red_disjoint G ha) hb)
  have ht : n + 2 ≤ #T := red_union G hcd (disjoint_left.mp (red_disjoint G hc) hd)
  have hi : #(S ∩ T) ≤ 1 := by
    apply le_trans (b := #({x} : Finset _)) _ (by simp)
    apply card_le_card
    intro y hy
    rw [mem_singleton]
    obtain ⟨hs', ht'⟩ := mem_inter.mp hy
    rcases mem_union.mp hs' with h₁ | h₁ <;> rcases mem_union.mp ht' with h₂ | h₂
    · exact unique_center G ha hc hac h₁ h₂
    · exact unique_center G ha hd had h₁ h₂
    · exact unique_center G hb hc hbc h₁ h₂
    · exact unique_center G hb hd hbd h₁ h₂
  have hdis : Disjoint (red G x) (S ∪ T) := by
    simp only [S, T, disjoint_union_right]
    exact ⟨⟨red_disjoint G ha, red_disjoint G hb⟩, ⟨red_disjoint G hc, red_disjoint G hd⟩⟩
  have hu := card_lt_univ_of_notMem (disjoint_left.mp hdis ha)
  rw [Fintype.card_fin] at hu
  have := card_union_add_card_inter S T
  omega

end RedNeighborhoods

/-- Rousseau–Sheehan (1978), the upper bound for a triangle against a book. -/
theorem r_book_b1_le (n : ℕ) (hn : 2 ≤ n) : BookGraph (2 * n + 3) 1 n → False := by
  by_cases h : n = 2
  · subst n
    exact r_book_gap1_le 1 le_rfl
  by_cases h' : n = 3
  · subst n
    exact r_book_gap2_le 1 le_rfl (by decide)
  intro G
  -- Two neighbors share the center, so their neighborhoods cover at most five vertices.
  have small (x) : #(red G x) ≤ 1 := by
    by_contra! hsize
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hsize
    have hlarge := red_union G hab (disjoint_left.mp (red_disjoint G ha) hb)
    have hi : 0 < #(red G a ∩ red G b) :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨reverse_red G ha, reverse_red G hb⟩⟩
    have := card_union_add_card_inter (red G a) (red G b)
    have := red_degree_le_three G a
    have := red_degree_le_three G b
    omega
  let x : Fin (2 * n + 3) := 0
  have hc : 1 < #(red G x)ᶜ := by
    rw [card_compl, Fintype.card_fin]
    have := small x
    omega
  obtain ⟨y, hy, hne⟩ := exists_mem_ne hc x
  have := red_union G hne.symm (mem_compl.mp hy)
  have := card_union_le (red G x) (red G y)
  have := small x
  have := small y
  omega

/-- Rousseau–Sheehan (1978). For n ≥ 2 the exact order is 2n + 3. -/
theorem r_book_b1_exact (n : ℕ) (hn : 2 ≤ n) : IsExactBook 1 n (2 * n + 3) :=
  ⟨r_book_b1_bipartite_ge n (by omega), r_book_b1_le n hn⟩

/-! ## Small exact values

In the finite constructions, bit j of row i records a red edge from i to j.
-/

private def fromRows {N : ℕ} (r : Fin N → ℕ) (i j : Fin N) : ℤ :=
  if (r i).testBit j.val then 1 else 0

/-- The red pentagon and its complement are both triangle-free. -/
theorem r_book_1_1_exact : IsExactBook 1 1 6 := by
  refine ⟨⟨fromRows ![0x12, 0x05, 0x0a, 0x14, 0x09], ?_, ?_, ?_, ?_, ?_⟩,
    r_book_diagonal_le 1 le_rfl⟩ <;> decide +kernel

theorem r_book_2_2_exact : IsExactBook 2 2 10 :=
  r_book_diagonal_paley_exact 9
    ((isPrimePow_nat_iff 9).mpr ⟨3, 2, by norm_num, by decide, rfl⟩) rfl

theorem r_book_2_4_exact : IsExactBook 2 4 13 := by
  refine ⟨⟨fromRows ![0x0e2, 0x185, 0x30a, 0x614, 0xc28, 0x851,
    0x721, 0xe03, 0xc46, 0x8cc, 0x1d8, 0x3b0], ?_, ?_, ?_, ?_, ?_⟩,
    r_book_gap2_le 2 (by decide) (by decide)⟩ <;> decide +kernel

theorem r_book_3_4_exact : IsExactBook 3 4 15 := by
  refine ⟨⟨fromRows ![0x007e, 0x0f81, 0x2c51, 0x18b1, 0x150d, 0x21c9, 0x2225,
    0x2c2a, 0x1632, 0x1942, 0x2196, 0x128e, 0x2b18, 0x14e4], ?_, ?_, ?_, ?_, ?_⟩,
    r_book_gap1_le 3 (by decide)⟩ <;> decide +kernel

theorem r_book_3_5_exact : IsExactBook 3 5 17 := by
  refine ⟨⟨fromRows ![0x5b82, 0xb605, 0x6d0a, 0xda14, 0xb528, 0x6b50, 0xd6a0, 0xad41,
    0x82b5, 0x056b, 0x0ad6, 0x14ad, 0x285b, 0x50b6, 0xa06d, 0x41da], ?_, ?_, ?_, ?_, ?_⟩,
    r_book_gap2_le 3 (by decide) (by decide)⟩ <;> decide +kernel
