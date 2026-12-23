import InfiniteC4Books
import C4OddBooks
import C4RegularParity
import C4MersenneAndExact41

/-!
# Quadrilaterals versus stars and books

The upper bounds use two-step walks in the red graph. The three finite
lower bounds use adjacency masks in the vertex order of the Graph6 files.
-/

open Finset

/-- The function g in the star and iterated book bounds. -/
def c4StarBound (n : ℕ) := n + (n - 1).sqrt + 2

namespace Parsons

variable {N n q : ℕ}

/-- The page constraint at N pages is vacuous. This lets us reuse the
two-step walk count on a graph given by the star avoidance condition. -/
private def asBook (G : C4StarGraph N n) : C4BookGraph N N where
  red := G.red
  loopless := G.loopless
  symm := G.symm
  c4 := G.c4
  pages := fun {_ _} ne h => (C4BookGraph.pages_iff G.loopless G.symm ne h).mpr (by omega)

/-- Minimum degree q + 1 leaves room for at most one missed endpoint
at each vertex. Even one extra neighbor would exceed that allowance. -/
private theorem regular (G : C4StarGraph N n) (hq : 2 ≤ q)
    (lower : n + q + 1 ≤ N) (upper : N ≤ q * (q + 1) + 2) :
    q * (q + 1) + 1 ≤ N ∧ ∀ x, (G.red x).card = q + 1 := by
  have deg (x) : q + 1 ≤ (G.red x).card := by have := G.star x; omega
  have count (x) : (G.red x).card * q + 1 ≤ N := by
    have hw := (asBook G).walks (mem_univ x) (Subset.refl (G.red x))
    simp only [asBook, inter_univ, card_univ, Fintype.card_fin] at hw
    have hl := sum_le_sum (s := G.red x) (f := fun _ => q + 1)
      (g := fun y => (G.red y).card) fun y _ => deg y
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_succ] at hl
    omega
  constructor
  · let x : Fin N := ⟨0, by omega⟩
    rw [Nat.mul_comm q]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right q (deg x)) 1).trans (count x)
  intro x
  refine le_antisymm ?_ (deg x)
  by_contra! h
  have hm := Nat.mul_le_mul_right q h
  rw [Nat.succ_mul, Nat.mul_comm (q + 1)] at hm
  have := count x
  omega

/-- With t ≤ 1 missed endpoints, the number of oriented triangle walks
from each vertex is the unique even integer in [q + 1 - t, q + 1]. -/
private theorem triangles (B : OddBooks.Regular (Fin N) q) {t : ℕ}
    (size : N = q * (q + 1) + 1 + t) (x : Fin N) :
    ∃ k : ℕ, (∑ y ∈ B.red x, (B.red y ∩ B.red x).card) = k + k ∧
      k + k ≤ q + 1 ∧ q + 1 ≤ k + k + t := by
  obtain ⟨k, hk⟩ := B.triangles x
  have h := OddBooks.endpoints B.red B.c4 x (B.red x)
  simp only [B.loopless, if_false, B.degree, hk] at h
  have hm := B.miss_count (t := t) (by rw [Fintype.card_fin, size]) x
  have := card_le_card (inter_subset_right (s₁ := B.red x)
    (s₂ := OddBooks.missed B.red x))
  exact ⟨k, hk, by omega, by omega⟩

/-- Each oriented triangle has three choices of starting vertex.
Select the rotation whose first vertex is least. -/
private theorem three_dvd (B : OddBooks.Regular (Fin N) q) :
    3 ∣ ∑ x, ∑ y ∈ B.red x, (B.red y ∩ B.red x).card := by
  let f (x y z : Fin N) : ℕ :=
    if y ∈ B.red x ∧ z ∈ B.red y ∧ x ∈ B.red z ∧ x < y ∧ x < z then 1 else 0
  have localCount (x y : Fin N) :
      (if y ∈ B.red x then (B.red y ∩ B.red x).card else 0) =
        ∑ z, (f x y z + f y z x + f z x y) := by
    rw [show B.red y ∩ B.red x = univ.filter (fun z => z ∈ B.red y ∧ x ∈ B.red z) by
      ext z; simp only [mem_inter, mem_filter, mem_univ, true_and, B.symm (x := z) (y := x)]]
    rw [card_filter, ite_sum_zero]
    refine sum_congr rfl fun z _ => ?_
    unfold f
    by_cases xy : x = y
    · subst y; simp [B.loopless]
    by_cases xz : x = z
    · subst z; simp [B.loopless]
    by_cases yz : y = z
    · subst z; simp [B.loopless]
    split_ifs <;> grind
  let a := ∑ x, ∑ y, ∑ z, f x y z
  have rot : ∑ x, ∑ y, ∑ z, f y z x = a := by rw [sum_comm_cycle, sum_comm_cycle]
  have rot' : ∑ x, ∑ y, ∑ z, f z x y = a := by rw [sum_comm_cycle]
  refine ⟨a, ?_⟩
  have expand (x) : ∑ y ∈ B.red x, (B.red y ∩ B.red x).card =
      ∑ y, (if y ∈ B.red x then (B.red y ∩ B.red x).card else 0) := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [expand, localCount, sum_add_distrib]
  rw [rot, rot']
  change a + a + a = 3 * a
  omega

private theorem small (B : OddBooks.Regular (Fin N) q)
    (size : N = q * (q + 1) + 2) (cases : q = 2 ∨ q = 3) : False := by
  have count (x) (_ : x ∈ (univ : Finset (Fin N))) :
      ∑ y ∈ B.red x, (B.red y ∩ B.red x).card = 2 * (q - 1) := by
    obtain ⟨k, hk, _, _⟩ := triangles B (t := 1) size x
    omega
  have h := three_dvd B
  rw [sum_const_nat count, card_univ, Fintype.card_fin, size] at h
  rcases cases with rfl|rfl <;> revert h <;> decide

end Parsons

/-- Under the quadrilateral constraint, minimum red degree at least
half the order forces every pair to be red, impossible on four vertices. -/
private theorem denseStar {N n : ℕ} (size : 4 ≤ N) (gap : 2 * n ≤ N)
    (G : C4StarGraph N n) : False := by
  have edge {x y : Fin N} (ne : x ≠ y) : y ∈ G.red x := by
    by_contra h
    have rev := mt G.symm.mp h
    have c := card_le_univ (insert x (insert y (G.red x ∪ G.red y)))
    rw [card_insert_of_notMem (by simp [ne, G.loopless, rev]),
      card_insert_of_notMem (by simp [h, G.loopless]), Fintype.card_fin] at c
    have := card_union_add_card_inter (G.red x) (G.red y)
    have := G.c4 ne
    have := G.star x
    have := G.star y
    omega
  obtain ⟨a, _, b, _, c, _, d, _, ab, ac, ad, bc, bd, cd⟩ :=
    three_lt_card.mp (show 3 < (univ : Finset (Fin N)).card by simp; omega)
  exact cd (card_le_one.mp (G.c4 ab) c (mem_inter.mpr ⟨edge ac, edge bc⟩)
    d (mem_inter.mpr ⟨edge ad, edge bd⟩))

/-- Parsons (1976), the star bound in Lemma 2 of Li–Lin–Peng.
The red graph is quadrilateral-free and its blue degrees are below n. -/
theorem r_c4_star_parsons_ub (n : ℕ) (hn : 2 ≤ n) {N : ℕ} (size : c4StarBound n ≤ N) :
    C4StarGraph N n → False := by
  intro G
  let q := N - n - 1
  unfold c4StarBound at size
  have := Nat.sqrt_pos.mpr (show 0 < n - 1 by omega)
  have hq : 2 ≤ q := by unfold q; omega
  have order : N = n + q + 1 := by unfold q; omega
  have sq := Nat.sqrt_lt.mp (show (n - 1).sqrt < q by omega)
  have upper : N ≤ q * (q + 1) + 1 := by rw [Nat.mul_succ]; omega
  obtain ⟨lower, deg⟩ := Parsons.regular G hq order.ge (by omega)
  let B : OddBooks.Regular (Fin N) q := ⟨G.red, G.loopless, G.symm, G.c4, deg⟩
  have eq := le_antisymm upper lower
  obtain ⟨k, _, h, h'⟩ := Parsons.triangles B (t := 0) eq ⟨0, by omega⟩
  have odd : Odd q := ⟨k - 1, by omega⟩
  exact B.obstruction (t := 0) (by rw [Fintype.card_fin, eq]) (by decide) odd
    (by norm_num; omega)

/-- The second assertion of Parsons' bound saves one vertex for n = q² + 1. -/
theorem r_c4_star_parsons_sq_ub (q : ℕ) (hq : 1 ≤ q) :
    C4StarGraph (q ^ 2 + 1 + q + 1) (q ^ 2 + 1) → False := by
  intro G
  by_cases one : q = 1
  · subst q; exact denseStar (by decide) (by decide) G
  have size : q ^ 2 + 1 + q + 1 = q * (q + 1) + 2 := by ring
  have deg := (Parsons.regular G (q := q) (by omega) le_rfl size.le).2
  let B : OddBooks.Regular (Fin (q ^ 2 + 1 + q + 1)) q :=
    ⟨G.red, G.loopless, G.symm, G.c4, deg⟩
  by_cases small : q < 4
  · exact Parsons.small B size (by omega)
  rcases Nat.even_or_odd q with even|odd
  · let R : C4RegularGraph (q ^ 2 + 1 + q + 1) (q + 1) :=
      ⟨G.red, G.loopless, G.symm, G.c4, deg⟩
    exact R.impossible (by ring) even (by omega)
  by_cases five : q = 5
  · subst q; exact B.five (by rw [Fintype.card_fin]; decide)
  apply B.obstruction (t := 1) (by rw [Fintype.card_fin, size]) (by decide) odd
  obtain ⟨k,hk⟩ := odd
  norm_num
  omega

/-- Apply the star bound inside the blue neighborhood of a vertex.
Each blue star there extends to a blue book with the vertex on its spine. -/
private theorem blueNeighborhood {N n k : ℕ} (G : C4BookGraph N n)
    (bound : ∀ {M}, k ≤ M → C4StarGraph M n → False)
    (x : Fin N) : N ≤ k + (G.red x).card := by
  let S := (univ \ G.red x).erase x
  have size : S.card = N - (G.red x).card - 1 := by
    unfold S
    rw [card_erase_of_mem (by simp [G.loopless]), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
  by_contra! h
  apply bound (M := S.card) (by omega)
  let e := S.equivFin.symm
  let v (i : Fin S.card) : Fin N := e i
  have inj : Function.Injective v := fun _ _ he => e.injective (Subtype.ext he)
  let R (i) := univ.filter fun j => v j ∈ G.red (v i)
  have mem (i j) : j ∈ R i ↔ v j ∈ G.red (v i) := by simp [R]
  refine ⟨R, fun i => mt (mem i i).mp (G.loopless _), fun {i j} =>
    (mem i j).trans (G.symm.trans (mem j i).symm), ?_, ?_⟩
  · intro i j ne
    have sub (k) (hk : k ∈ R i ∩ R j) : v k ∈ G.red (v i) ∩ G.red (v j) :=
      mem_inter.mpr ⟨(mem i k).mp (mem_inter.mp hk).1, (mem j k).mp (mem_inter.mp hk).2⟩
    exact card_le_one.mpr fun k hk l hl =>
      inj (card_le_one.mp (G.c4 (inj.ne ne)) _ (sub k hk) _ (sub l hl))
  intro i
  obtain ⟨ne, hy⟩ := mem_erase.mp (show v i ∈ S from (e i).property)
  have blue := (mem_sdiff.mp hy).2
  have count : (R i).card = (G.red (v i) \ G.red x).card := by
    refine card_bij (fun j _ => v j) ?_ (fun _ _ _ _ he => inj he) ?_
    · intro j hj
      exact mem_sdiff.mpr ⟨(mem i j).mp hj, (mem_sdiff.mp
        (mem_erase.mp (show v j ∈ S from (e j).property)).2).2⟩
    intro z hz
    obtain ⟨hz, out⟩ := mem_sdiff.mp hz
    have zx : z ≠ x := fun he => blue (G.symm.mp (he ▸ hz : x ∈ G.red (v i)))
    obtain ⟨j, hj⟩ := e.surjective ⟨z, mem_erase.mpr ⟨zx, mem_sdiff.mpr ⟨mem_univ _, out⟩⟩⟩
    have he : v j = z := congrArg Subtype.val hj
    exact ⟨j, (mem i j).mpr (he.symm ▸ hz), he⟩
  have := G.book ne.symm blue
  have := card_union_add_card_inter (G.red x) (G.red (v i))
  have hs := card_sdiff_add_card_inter (G.red (v i)) (G.red x)
  rw [inter_comm] at hs
  omega

/-- Faudree–Rousseau–Sheehan (1978), iterating the star bound.
The one-page exception is settled separately by r_c4_b1_eq_7. -/
theorem r_c4_book_frs_gg_ub (n : ℕ) (hn : 2 ≤ n) :
    C4BookGraph (c4StarBound (c4StarBound n)) n → False := by
  intro G
  exact r_c4_star_parsons_ub (c4StarBound n) (by unfold c4StarBound; omega) le_rfl
    ⟨G.red, G.loopless, G.symm, G.c4, blueNeighborhood G (r_c4_star_parsons_ub n hn)⟩

theorem r_c4_b44_le_61 : C4BookGraph 61 44 → False := by
  rw [← show c4StarBound (c4StarBound 44) = 61 by decide +kernel]
  exact r_c4_book_frs_gg_ub 44 (by decide)

theorem r_c4_b45_le_62 : C4BookGraph 62 45 → False := by
  rw [← show c4StarBound (c4StarBound 45) = 62 by decide +kernel]
  exact r_c4_book_frs_gg_ub 45 (by decide)

theorem r_c4_b46_le_63 : C4BookGraph 63 46 → False := by
  rw [← show c4StarBound (c4StarBound 46) = 63 by decide +kernel]
  exact r_c4_book_frs_gg_ub 46 (by decide)

/-- Section 2's double count can be closed by counting low neighbors
globally. Every vertex above degree m needs two low neighbors. Counting
ordered pairs of lows at their common centers rules this out. -/
private theorem lowCount {N n m : ℕ} (G : C4BookGraph N n)
    (gap : N = n + 2 * m + 1) (hm : 4 ≤ m) (small : N < m * (m + 1)) : False := by
  have hi : ∑ x ∈ (G.low m)ᶜ, G.lowDegree m x = (G.low m)ᶜ.card * 2 := by
    apply sum_const_nat
    intro x hx
    have := OddBooks.high_misses G gap (by omega) hm (mem_compl.mp hx)
    have := G.at_most_two gap x
    omega
  have count := sum_compl_add_sum (G.low m) (G.lowDegree m)
  rw [hi, card_compl, Fintype.card_fin, G.incidences] at count
  have := G.low_pairs gap
  have := Nat.mul_le_mul_left (G.low m).card hm
  omega

/-- Pure-kernel formalization of the published Theorem 1 of Tianyu Li,
Qizhong Lin and Xing Peng, *Ramsey numbers of quadrilateral versus books*,
J. Graph Theory (2023), arXiv:2108.11201. -/
theorem r_c4_book_lilp_thm1 (m t : ℕ) (hm : 4 ≤ m) (ht : t ≤ m - 1) :
    C4BookGraph (m ^ 2 + t) ((m - 1) ^ 2 + t - 2) → False := by
  intro G
  have h := Nat.sub_add_cancel (show 1 ≤ m by omega)
  have sq : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by
    nlinarith only [congrArg (fun x : ℕ => x ^ 2) h, h]
  have := Nat.pow_le_pow_left (show 3 ≤ m - 1 by omega) 2
  apply lowCount G _ hm
  · rw [Nat.mul_succ, ← pow_two]
    omega
  · omega

theorem r_c4_b35_le_50 : C4BookGraph 50 35 → False :=
  r_c4_book_lilp_thm1 7 1 (by decide) (by decide)

theorem r_c4_b36_le_51 : C4BookGraph 51 36 → False :=
  r_c4_book_lilp_thm1 7 2 (by decide) (by decide)

theorem r_c4_b37_le_52 : C4BookGraph 52 37 → False :=
  r_c4_book_lilp_thm1 7 3 (by decide) (by decide)

theorem r_c4_b39_le_54 : C4BookGraph 54 39 → False :=
  r_c4_book_lilp_thm1 7 5 (by decide) (by decide)

theorem r_c4_b48_le_65 : C4BookGraph 65 48 → False :=
  r_c4_book_lilp_thm1 8 1 (by decide) (by decide)

theorem r_c4_b67_le_86 : C4BookGraph 86 67 → False :=
  r_c4_book_lilp_thm1 9 5 (by decide) (by decide)

namespace BookMasks

private def mask (N r : ℕ) : Finset (Fin N) := univ.filter fun j => r.testBit j.val

private def weight (N r : ℕ) := ((List.range N).filter r.testBit).length

private theorem card_mask (N r : ℕ) : (mask N r).card = weight N r := by
  unfold weight
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro j hj
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr j.isLt, (mem_filter.mp hj).2⟩)
  · intro j hj
    obtain ⟨h, b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    exact ⟨⟨j, List.mem_range.mp h⟩, mem_filter.mpr ⟨mem_univ _, b⟩, rfl⟩

/-- Clearing the lowest bit tests the intersection bound. Then min 1 t
counts common neighbors for masks supported on the vertex set. On a blue
edge, inclusion-exclusion uses the two row weights even at unequal degrees. -/
private def valid (N n : ℕ) (rows : List ℕ) : Bool :=
  let r := fun i => rows.getD i 0
  let V := List.range N
  V.all fun i => !(r i).testBit i &&
    V.all fun j =>
      let t := r i &&& r j
      ((r i).testBit j == (r j).testBit i) &&
        (i == j || ((t &&& (t - 1)) == 0 &&
          ((r i).testBit j || decide
            (N + min 1 t ≤ n + weight N (r i) + weight N (r j) + 1))))

private theorem realize {N n : ℕ} {rows : List ℕ} (good : valid N n rows) :
    Nonempty (C4BookGraph N n) := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at good
  let r (i : Fin N) := rows.getD i.val 0
  let R (i : Fin N) := mask N (r i)
  have sym {i j : Fin N} : j ∈ R i ↔ i ∈ R j := by
    simp only [R, mask, r, mem_filter, mem_univ, true_and, (good i i.isLt).2 j j.isLt |>.1]
  have irr (i : Fin N) : i ∉ R i := fun h =>
    Bool.false_ne_true ((good i i.isLt).1.symm.trans (mem_filter.mp h).2)
  have common {i j : Fin N} (hne : i ≠ j) :
      (R i ∩ R j).card ≤ min 1 (r i &&& r j) := by
    let t := r i &&& r j
    have bit (k : Fin N) (hk : k ∈ R i ∩ R j) : t.testBit k = true := by
      unfold t
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(mem_filter.mp (mem_inter.mp hk).1).2, (mem_filter.mp (mem_inter.mp hk).2).2⟩
    by_cases hz : t = 0
    · have empty : R i ∩ R j = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun k hk => ?_
        have := bit k hk
        simp [hz] at this
      simp [empty]
    rw [min_eq_left (Nat.pos_of_ne_zero hz)]
    refine card_le_one.mpr fun k hk l hl => ?_
    have a := bit k hk
    have b := bit l hl
    have one := (((good i i.isLt).2 j j.isLt).2.resolve_left (mt Fin.ext hne)).1
    obtain ⟨p, hp⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz).mp one
    simp only [hp, Nat.testBit_two_pow, decide_eq_true_eq] at a b
    exact Fin.ext (a.symm.trans b)
  refine ⟨⟨R, irr, sym, fun {_ _} ne => (common ne).trans (min_le_left _ _), ?_⟩⟩
  intro i j hne h
  apply (C4BookGraph.pages_iff irr sym hne h).mpr
  have bound : N + min 1 (r i &&& r j) ≤ n + weight N (r i) + weight N (r j) + 1 :=
    (((good i i.isLt).2 j j.isLt).2.resolve_left (mt Fin.ext hne)).2.resolve_left
      (fun hb => h (mem_filter.mpr ⟨mem_univ _, hb⟩))
  have union := card_union_add_card_inter (R i) (R j)
  rw [show (R i).card = _ from card_mask N (r i),
    show (R j).card = _ from card_mask N (r j)] at union
  have := common hne
  omega

/-- Adjacency rows of C4_B_35_n47.g6. -/
private def rows35 : List ℕ :=
  [0x080082104100, 0x000000803d00, 0x100410880080, 0x204009000110, 0x008140010108,
   0x011004440040, 0x040220200120, 0x020800408104, 0x0000000000db, 0x041041082000,
   0x000208430002, 0x408020840002, 0x210850000002, 0x004004208202, 0x780100000001,
   0x084200042080, 0x010120080410, 0x0a0405000400, 0x088008008820, 0x0c0010010204,
   0x00006e000001, 0x108802002040, 0x2010020004a0, 0x000103000806, 0x010002820208,
   0x000001f00001, 0x020100122020, 0x040800140408, 0x208200081004, 0x004400110840,
   0x401000101210, 0x07a000000001, 0x002804814010, 0x402010008440, 0x107020020004,
   0x002108201080, 0x002440400220, 0x001f80000000, 0x20042000a008, 0x000090240810,
   0x100081011020, 0x440084020080, 0x020088080240, 0x0000000ec001, 0x410400204004,
   0x004010405008, 0x120240004800]

/-- Adjacency rows of C4_B_36_n48.g6. -/
private def rows36 : List ℕ :=
  [0x110003090000, 0x420040204008, 0x040600040808, 0x200014000206, 0x902000104800,
   0x008205200100, 0x080818180000, 0x010c80024000, 0x010228000220, 0x000822001108,
   0x04400e004000, 0x10c100000014, 0x801402200200, 0xa20089000000, 0x080080000492,
   0x200120700000, 0x381240000001, 0x032004800080, 0x482401000004, 0x024420000041,
   0x240800008050, 0x800100009022, 0x5000b0008000, 0x848050020000, 0x008082042021,
   0x040001001601, 0x202000020428, 0x010040002540, 0x880000c00048, 0x002000488300,
   0x008408810002, 0x001001406080, 0x094000208800, 0x041000010124, 0x0000400c1084,
   0x4080001002c0, 0x006280011000, 0x001024060010, 0x021100080c00, 0x000841800820,
   0x000108020181, 0x4040000a2002, 0x000202900404, 0x000110054040, 0x400000410811,
   0x00000411a008, 0x120800440002, 0x000010a03010]

/-- Adjacency rows of C4_B_37_n50.g6. -/
private def rows37 : List ℕ :=
  [0x008010800005c, 0x0841008028100, 0x0600820420001, 0x0003480040401, 0x0064004200021,
   0x2002004400310, 0x0010101012001, 0x001080e840000, 0x0001110401022, 0x2488000048020,
   0x2220002001808, 0x000020401d400, 0x0004900080d00, 0x3001a01000040, 0x0008408610800,
   0x0040041040a02, 0x0c12000004840, 0x08000a4000006, 0x0014020008288, 0x0504089001000,
   0x0022278000000, 0x020d040004010, 0x0000403004124, 0x1400544000080, 0x000008248a040,
   0x08a0001400480, 0x00000808208b0, 0x2000000184083, 0x1038080100100, 0x0004200160004,
   0x0202100b08000, 0x00080150a0008, 0x0000040801141, 0x0181020102800, 0x1140000c04008,
   0x004a000003084, 0x040020020210a, 0x0800840110028, 0x10000202c1010, 0x0080890204200,
   0x03000100500c0, 0x0440012100410, 0x0120c00008012, 0x0908202000201, 0x02d0600080000,
   0x2110040200404, 0x0021000890204, 0x1082002030002, 0x2804410802000, 0x1200008002620]

end BookMasks

theorem r_c4_b35_ge_48 : Nonempty (C4BookGraph 47 35) :=
  BookMasks.realize (rows := BookMasks.rows35) (by decide +kernel)

theorem r_c4_b36_ge_49 : Nonempty (C4BookGraph 48 36) :=
  BookMasks.realize (rows := BookMasks.rows36) (by decide +kernel)

theorem r_c4_b37_ge_51 : Nonempty (C4BookGraph 50 37) :=
  BookMasks.realize (rows := BookMasks.rows37) (by decide +kernel)

/-- Two disjoint red triangles show why the iterated bound needs n ≥ 2. -/
theorem r_c4_b1_frs_counterexample : Nonempty (C4BookGraph (c4StarBound (c4StarBound 1)) 1) := by
  rw [show c4StarBound (c4StarBound 1) = 6 by decide +kernel]
  exact BookMasks.realize (rows := [6, 5, 3, 48, 40, 24]) (by decide +kernel)

theorem r_c4_b1_eq_7 : IsExactC4Book 1 7 := by
  have lo := r_c4_b1_frs_counterexample
  rw [show c4StarBound (c4StarBound 1) = 6 by decide +kernel] at lo
  refine ⟨lo, fun G => r_c4_star_parsons_ub 4 (by decide) (N := 7) (by decide +kernel)
    ⟨G.red, G.loopless, G.symm, G.c4, ?_⟩⟩
  exact blueNeighborhood G (fun h => denseStar h (by omega))

theorem r_c4_b48_ge_64 : Nonempty (C4BookGraph 63 48) := by
  have lower : Nonempty (C4BookGraph 63 47) :=
    r_c4_book_pow2_r_lines_ge 3 0 (by decide) (by decide)
  obtain ⟨G⟩ := lower
  exact ⟨⟨G.red, G.loopless, G.symm, G.c4,
    fun {_ _} ne h => Nat.lt_succ_of_lt (G.pages ne h)⟩⟩

private theorem twoValues {n l : ℕ} (lo : Nonempty (C4BookGraph l n))
    (hi : C4BookGraph (l + 2) n → False) :
    IsExactC4Book n (l + 1) ∨ IsExactC4Book n (l + 2) := by
  by_cases mid : Nonempty (C4BookGraph (l + 1) n)
  · exact .inr ⟨mid, hi⟩
  exact .inl ⟨lo, fun G => mid ⟨G⟩⟩

private theorem threeValues {n l : ℕ} (lo : Nonempty (C4BookGraph l n))
    (hi : C4BookGraph (l + 3) n → False) :
    IsExactC4Book n (l + 1) ∨ IsExactC4Book n (l + 2) ∨ IsExactC4Book n (l + 3) := by
  by_cases mid : Nonempty (C4BookGraph (l + 1) n)
  · exact .inr (twoValues mid hi)
  exact .inl ⟨lo, fun G => mid ⟨G⟩⟩

theorem r_c4_b37_window : IsExactC4Book 37 51 ∨ IsExactC4Book 37 52 :=
  twoValues r_c4_b37_ge_51 r_c4_b37_le_52

theorem r_c4_b48_window : IsExactC4Book 48 64 ∨ IsExactC4Book 48 65 :=
  twoValues r_c4_b48_ge_64 r_c4_b48_le_65

theorem r_c4_b35_window :
    IsExactC4Book 35 48 ∨ IsExactC4Book 35 49 ∨ IsExactC4Book 35 50 :=
  threeValues r_c4_b35_ge_48 r_c4_b35_le_50

theorem r_c4_b36_window :
    IsExactC4Book 36 49 ∨ IsExactC4Book 36 50 ∨ IsExactC4Book 36 51 :=
  threeValues r_c4_b36_ge_49 r_c4_b36_le_51

theorem r_c4_b44_window :
    IsExactC4Book 44 59 ∨ IsExactC4Book 44 60 ∨ IsExactC4Book 44 61 :=
  threeValues r_c4_b44_ge_59 r_c4_b44_le_61

theorem r_c4_b45_window :
    IsExactC4Book 45 60 ∨ IsExactC4Book 45 61 ∨ IsExactC4Book 45 62 :=
  threeValues r_c4_b45_ge_60 r_c4_b45_le_62

theorem r_c4_b46_window :
    IsExactC4Book 46 61 ∨ IsExactC4Book 46 62 ∨ IsExactC4Book 46 63 :=
  threeValues r_c4_b46_ge_61 r_c4_b46_le_63
