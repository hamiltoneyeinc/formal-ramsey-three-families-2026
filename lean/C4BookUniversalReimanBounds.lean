import C4MersenneAndExact41
import C4FRS7LowerWindowStructure

/-!
# Four-cycles versus books

The two-path count of Kővári–Sós–Turán (1954) gives Reiman's bound (1958).
Counting paths across blue edges gives a second quadratic for the book
problem studied by Faudree–Rousseau–Sheehan (1978). The exact families
use polarity graphs related to the projective-plane constructions of Parsons (1976).
-/

open Finset

namespace C4BookGraph

/-- Increasing the number of pages preserves a coloring. -/
def mono {N n n' : ℕ} (hn : n ≤ n') (G : C4BookGraph N n) : C4BookGraph N n' :=
  { G with pages := fun h e => (G.pages h e).trans_le hn }

/-- The induced coloring on the first N' vertices. -/
def restrict {N N' n : ℕ} (hN : N' ≤ N) (G : C4BookGraph N n) : C4BookGraph N' n := by
  let f := Fin.castLE hN
  have inj : Function.Injective f := Fin.castLE_injective hN
  let R (x) := univ.filter fun y => f y ∈ G.red (f x)
  have mem (x y) : y ∈ R x ↔ f y ∈ G.red (f x) := by simp [R]
  refine ⟨R, fun x => mt (mem x x).mp (G.loopless _),
    fun {x y} => (mem x y).trans (G.symm.trans (mem y x).symm), ?_, ?_⟩
  · intro x y h
    refine le_trans (card_le_card_of_injOn f ?_ inj.injOn) (G.c4 (inj.ne h))
    intro z hz
    exact mem_inter.mpr ⟨(mem x z).mp (mem_inter.mp hz).1, (mem y z).mp (mem_inter.mp hz).2⟩
  · intro x y h e
    refine lt_of_le_of_lt (card_le_card_of_injOn f ?_ inj.injOn)
      (G.pages (inj.ne h) (mt (mem x y).mpr e))
    intro z hz
    obtain ⟨_, hx, hy, hx', hy'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, inj.ne hx, inj.ne hy,
      mt (mem x z).mpr hx', mt (mem y z).mpr hy'⟩

variable {N n : ℕ} (G : C4BookGraph N n)

private theorem sum_neighbor_degrees :
    ∑ x, ∑ y ∈ G.red x, G.deg y = ∑ y, G.deg y ^ 2 := by
  calc
    _ = ∑ y, ∑ _x ∈ G.red y, G.deg y := sum_comm' fun x y => by
      simp only [mem_univ, true_and, and_true, G.symm (x := x) (y := y)]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, deg, sq]

private theorem degree_cauchy :
    (∑ x, G.deg x) ^ 2 ≤ N * ∑ x, G.deg x ^ 2 := by
  simpa only [card_univ, Fintype.card_fin, Nat.cast_id] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := G.deg)

end C4BookGraph

/-- Reiman's degree-sum inequality for an arbitrary four-cycle-free graph. -/
theorem reiman_c4_free_degree_sum_bound {N : ℕ} (R : Fin N → Finset (Fin N))
    (loopless : ∀ x, x ∉ R x) (symm : ∀ {x y}, y ∈ R x ↔ x ∈ R y)
    (c4 : ∀ {x y}, x ≠ y → (R x ∩ R y).card ≤ 1) :
    (∑ x, (R x).card) ^ 2 ≤ N * (∑ x, (R x).card) + N ^ 2 * (N - 1) := by
  let G : C4BookGraph N (N + 1) := ⟨R, loopless, symm, c4, fun _ _ =>
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin N))⟩
  have row (x : Fin N) : ∑ y ∈ G.red x, G.deg y ≤ G.deg x + (N - 1) := by
    have h := G.walks (mem_univ x) (Subset.refl (G.red x))
    simp only [inter_univ, card_univ, Fintype.card_fin] at h
    unfold C4BookGraph.deg
    omega
  have h := sum_le_sum (s := univ) fun x _ => row x
  rw [G.sum_neighbor_degrees, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    card_univ, Fintype.card_fin] at h
  exact G.degree_cauchy.trans ((Nat.mul_le_mul_left N h).trans_eq
    (by rw [mul_add, ← mul_assoc, ← sq]))

namespace C4BookGraph

variable {N n : ℕ} (G : C4BookGraph N n)

/-- At x the blue endpoints account for all two-step walks except the d(x)
returns and at most d(x) walks along the edges of red triangles. -/
private theorem blue_row (x : Fin N) :
    let k := N - 1 - n
    N * k + 2 * (∑ y ∈ G.red x, G.deg y) + G.deg x ^ 2 ≤
      (N + k) * G.deg x + (∑ y, G.deg y) + k := by
  intro k
  let B := univ \ insert x (G.red x)
  let c (y) := (G.red y ∩ G.red x).card
  have parts (f : Fin N → ℕ) :
      (∑ y ∈ B, f y) + (f x + ∑ y ∈ G.red x, f y) = ∑ y, f y := by
    rw [← sum_insert (G.loopless x), sum_sdiff (subset_univ _)]
  have size : B.card + (G.deg x + 1) = N := by
    simpa only [B, card_insert_of_notMem (G.loopless x), card_univ, Fintype.card_fin] using
      card_sdiff_add_card_eq_card (subset_univ (insert x (G.red x)))
  have red : ∑ y ∈ G.red x, c y ≤ G.deg x := by
    have h := sum_le_sum (s := G.red x) (f := c) (g := fun _ => 1) fun y hy =>
      G.c4 (show y ≠ x from fun e => G.loopless x (e ▸ hy))
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using h
  have walks := parts c
  rw [show c x = G.deg x by simp [c, deg],
    show ∑ y, c y = ∑ y ∈ G.red x, G.deg y by
      simpa only [c, inter_univ, deg] using G.exchange (G.red x) univ] at walks
  have blue := sum_le_sum (s := B) (f := fun y => k + c y)
      (g := fun y => G.deg x + G.deg y) fun y hy => by
    obtain ⟨hne, hn⟩ := not_or.mp (mt mem_insert.mpr (mem_sdiff.mp hy).2)
    have := G.book (Ne.symm hne) hn
    have := card_union_add_card_inter (G.red x) (G.red y)
    simp only [c, deg, inter_comm (G.red y) (G.red x)]
    unfold k
    omega
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at blue
  linarith only [blue, walks, red, parts G.deg, congrArg (· * k) size,
    congrArg (· * G.deg x) size]

private theorem blue_quadratic :
    let k := N - 1 - n
    3 * (∑ x, G.deg x) ^ 2 + N ^ 2 * (N * k) ≤
      N * ((2 * N + k) * (∑ x, G.deg x) + N * k) := by
  have h := sum_le_sum (s := univ) fun x _ => G.blue_row x
  simp only [sum_add_distrib, ← mul_sum, G.sum_neighbor_degrees, sum_const,
    nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin] at h
  linarith only [G.degree_cauchy, Nat.mul_le_mul_left N h]

end C4BookGraph

/-- The two quadratics in the average degree x are incompatible above
the critical gap 2m − 1, where m is the upper root of Reiman's quadratic. -/
private theorem quadratic_obstruction {N x k : ℝ} (hN : 7 ≤ N) (hk : 0 ≤ k)
    (hq : 4 * N - 3 < k ^ 2) (hr : x ^ 2 - x ≤ N - 1)
    (hb : 3 * x ^ 2 - (2 * N + k) * x + k * (N - 1) ≤ 0) : False := by
  let m := (1 + Real.sqrt (4 * N - 3)) / 2
  have rad : 0 ≤ 4 * N - 3 := by linarith
  have hm : N = m ^ 2 - m + 1 := by
    unfold m
    linarith only [Real.sq_sqrt rad]
  have low : 3 ≤ m := by
    unfold m
    linarith only [Real.le_sqrt_of_sq_le (show (5 : ℝ) ^ 2 ≤ 4 * N - 3 by linarith)]
  have high : x ≤ m := by
    unfold m
    linarith only [Real.le_sqrt_of_sq_le (show (2 * x - 1) ^ 2 ≤ 4 * N - 3 by
      linarith only [hr])]
  have gap : 2 * m - 1 < k := by
    unfold m
    linarith only [(Real.sqrt_lt rad hk).mpr hq]
  have aux := mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr low)
  have slope : 0 < N - 1 - x := by linarith only [hm, high, low, aux]
  have factor : 0 < 2 * m ^ 2 - 3 * m + 1 - 3 * x := by linarith only [high, aux]
  have identity : 3 * x ^ 2 - (2 * N + k) * x + k * (N - 1) =
      (m - x) * (2 * m ^ 2 - 3 * m + 1 - 3 * x) + (k - (2 * m - 1)) * (N - 1 - x) := by
    rw [hm]
    ring
  rw [identity] at hb
  exact (not_lt_of_ge hb) (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr high) factor.le) (mul_pos (sub_pos.mpr gap) slope))

/-- The strict quadratic inequality excludes every coloring of order N. -/
theorem r_c4_book_universal_quadratic_le (n N : ℕ) (hN : 7 ≤ N)
    (hquad : 4 * N - 3 < (N - 1 - n) ^ 2) : C4BookGraph N n → False := by
  intro G
  let S := ∑ x, G.deg x
  let k := N - 1 - n
  have pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have reiman : S ^ 2 ≤ N * S + N ^ 2 * (N - 1) :=
    reiman_c4_free_degree_sum_bound G.red G.loopless G.symm G.c4
  have blue : 3 * S ^ 2 + N ^ 2 * (N * k) ≤ N * ((2 * N + k) * S + N * k) :=
    G.blue_quadratic
  have r := (Nat.cast_le (α := ℝ)).mpr reiman
  have b := (Nat.cast_le (α := ℝ)).mpr blue
  have q := (Nat.cast_lt (α := ℝ)).mpr hquad
  push_cast [Nat.cast_sub (show 1 ≤ N by omega)] at r
  push_cast at b
  rw [Nat.cast_sub (show 3 ≤ 4 * N by omega)] at q
  push_cast at q
  apply quadratic_obstruction (N := N) (x := (S : ℝ) / N) (k := k)
    (by exact_mod_cast hN) (Nat.cast_nonneg _) q
  · field_simp
    linarith only [r]
  · field_simp
    linarith only [b]

/-- The first integral order strictly above the larger quadratic root. -/
theorem r_c4_book_universal_sqrt_le (n : ℕ) (hn : 1 ≤ n) :
    C4BookGraph (n + 4 + Nat.sqrt (4 * n + 5)) n → False := by
  let s := Nat.sqrt (4 * n + 5)
  have hs : 3 ≤ s := Nat.le_sqrt.mpr (by omega)
  apply r_c4_book_universal_quadratic_le n _ (by omega)
  rw [show n + 4 + s - 1 - n = s + 3 by omega,
    show 4 * (n + 4 + s) - 3 = 4 * n + 4 * s + 13 by omega]
  have h : 4 * n + 5 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  linarith only [h]

/-- The excess order of a coloring has leading coefficient at most two. -/
theorem r_c4_book_ratio_ub {n N : ℕ} (hn : 1 ≤ n) (G : C4BookGraph N n) :
    (N : ℝ) - n ≤ 2 * Real.sqrt n + 4 := by
  have bound : N ≤ n + 3 + Nat.sqrt (4 * n + 5) :=
    le_of_not_gt fun h => r_c4_book_universal_sqrt_le n hn (G.restrict (by omega))
  have hs : (Nat.sqrt (4 * n + 5) : ℝ) ^ 2 ≤ 4 * (n : ℝ) + 5 := by
    exact_mod_cast Nat.sqrt_le' (4 * n + 5)
  have h1 := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have h2 : (Nat.sqrt (4 * n + 5) : ℝ) ≤ 2 * Real.sqrt n + 1 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [hs, h1, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h := (Nat.cast_le (α := ℝ)).mpr bound
  push_cast at h
  linarith only [h, h2]

/-- At q² − q pages the integral upper bound is two above the exact
threshold whenever the polarity construction attains order q² + q. -/
private theorem exact_sub0_gap (q : ℕ) (hq : 4 ≤ q)
    (hex : IsExactC4Book (q ^ 2 - q) (q ^ 2 + q + 1)) :
    let n := q ^ 2 - q
    let r := n + 2 * q + 1
    IsExactC4Book n r ∧ n + 4 + Nat.sqrt (4 * n + 5) = r + 2 ∧
      (r : ℝ) - (n + 2 * Real.sqrt n) ∈ Set.Ioo 2 3 := by
  intro n r
  have nq : n + q = q ^ 2 := Nat.sub_add_cancel (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [show r = q ^ 2 + q + 1 by unfold r; omega]
    exact hex
  · have h : 2 * q - 1 + 1 = 2 * q := by omega
    have lower : 2 * q - 1 ≤ Nat.sqrt (4 * n + 5) := Nat.le_sqrt'.mpr (by
      linarith only [nq, h, congrArg (· ^ 2) h])
    have upper : Nat.sqrt (4 * n + 5) < 2 * q := Nat.sqrt_lt'.mpr (by
      linarith only [nq, hq])
    unfold r
    omega
  · have e : (n : ℝ) + q = (q : ℝ) ^ 2 := by exact_mod_cast nq
    have h : 4 ≤ (q : ℝ) := by exact_mod_cast hq
    have lo : (q : ℝ) - 1 < Real.sqrt n :=
      (Real.lt_sqrt (by linarith)).mpr (by linarith only [e, h])
    have hi : Real.sqrt n < (q : ℝ) - 1 / 2 :=
      (Real.sqrt_lt' (by linarith)).mpr (by linarith only [e])
    unfold r
    push_cast
    constructor <;> linarith only [lo, hi]

/-- Every prime power at least four gives an exact threshold with
additive error strictly between two and three relative to n + 2√n. -/
theorem r_c4_book_prime_power_asymptotic_sharp (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a)
    (hq : 4 ≤ p ^ a) :
    let q := p ^ a
    let n := q ^ 2 - q
    let r := n + 2 * q + 1
    IsExactC4Book n r ∧ n + 4 + Nat.sqrt (4 * n + 5) = r + 2 ∧
      (r : ℝ) - (n + 2 * Real.sqrt n) ∈ Set.Ioo 2 3 :=
  exact_sub0_gap _ hq (r_c4_book_all_prime_powers_sub0_exact p a hp ha hq)

/-- Even exponents at least four give composite Mersenne parameters and unboundedly
many distinct page counts with the same leading coefficient two. -/
theorem r_c4_book_mersenne_asymptotic_sharp :
    Set.Infinite {n : ℕ | ∃ a : ℕ, 3 ≤ a ∧
      let q := 2 ^ a - 1
      let r := n + 2 * q + 1
      4 ≤ q ∧ ¬ q.Prime ∧ n = q ^ 2 - q ∧ IsExactC4Book n r ∧
        n + 4 + Nat.sqrt (4 * n + 5) = r + 2 ∧
        (r : ℝ) - (n + 2 * Real.sqrt n) ∈ Set.Ioo 2 3} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let a := 2 * (b + 2)
  let q := 2 ^ a - 1
  have ha : 3 ≤ a := by unfold a; omega
  have growth : a ≤ q := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
  have hq : 4 ≤ q := by unfold a at growth; omega
  have composite : ¬ q.Prime :=
    Nat.not_prime_of_dvd_of_lt (Nat.pow_sub_one_dvd_pow_sub_one 2 (show 2 ∣ a from
      ⟨b + 2, rfl⟩)) (by decide) (by change 3 < q; omega)
  refine ⟨q ^ 2 - q, ⟨a, ha, hq, composite, rfl,
    exact_sub0_gap q hq (r_c4_book_mersenne_sub0_exact a ha)⟩, ?_⟩
  have : 2 * q ≤ q ^ 2 := by nlinarith
  unfold a at growth
  omega
