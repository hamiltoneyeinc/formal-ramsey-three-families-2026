import InfiniteC4Books
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Quadrilaterals, books and stars

For q ≥ 3 and n ≤ q² − 2, both avoidance conditions force degree q + 1
at order n + 2q + 2. At order q² + q + 2, odd degree q + 1 forces a
matching of the pairs missed by two-step walks. The two eigenspaces of
the matching matrix give incompatible square conditions.
-/

open Finset

/-- A quadrilateral-free red graph with blue degree less than k. -/
structure C4StarGraph (N k : ℕ) where
  red : Fin N → Finset (Fin N)
  loopless : ∀ x, x ∉ red x
  symm : ∀ {x y}, y ∈ red x ↔ x ∈ red y
  c4 : ∀ {x y}, x ≠ y → (red x ∩ red y).card ≤ 1
  star : ∀ x, N ≤ k + (red x).card

/-- A regular quadrilateral-free graph on N vertices. -/
structure C4RegularGraph (N d : ℕ) where
  red : Fin N → Finset (Fin N)
  loopless : ∀ x, x ∉ red x
  symm : ∀ {x y}, y ∈ red x ↔ x ∈ red y
  c4 : ∀ {x y}, x ≠ y → (red x ∩ red y).card ≤ 1
  degree : ∀ x, (red x).card = d

variable {N n q : ℕ}

/-- The degree lower bound gives enough distinct red neighbors at each blue edge. -/
private def bookOfDegree {d : ℕ} (R : Fin N → Finset (Fin N))
    (irr : ∀ x, x ∉ R x) (sym : ∀ {x y}, y ∈ R x ↔ x ∈ R y)
    (c4 : ∀ {x y}, x ≠ y → (R x ∩ R y).card ≤ 1)
    (deg : ∀ x, d ≤ (R x).card) (order : N ≤ n + 2 * d) : C4BookGraph N n where
  red := R
  loopless := irr
  symm := sym
  c4 := c4
  pages := by
    intro x y hxy h
    apply (C4BookGraph.pages_iff irr sym hxy h).mpr
    have := card_union_add_card_inter (R x) (R y)
    have := c4 hxy
    have := deg x
    have := deg y
    omega

/-- At a vertex of degree q − r, the blue neighborhood has minimum red
degree at least q + 1 + r, yet contains fewer than q² + q + r vertices. -/
theorem C4BookGraph.degree_at_gap_two (G : C4BookGraph N n)
    (gap : N = n + 2 * q + 2) (hq : 3 ≤ q) (upper : n ≤ q^2 - 2) (x : Fin N) :
    (G.red x).card = q + 1 := by
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) q
  have bound : n + 2 ≤ q^2 := by omega
  have lower (v : Fin N) : q + 1 ≤ (G.red v).card := by
    by_contra! h
    let r := q - (G.red v).card
    have hr : r + (G.red v).card = q := Nat.sub_add_cancel (by omega)
    let S := (univ \ G.red v).erase v
    have hs : S.card = N - (G.red v).card - 1 := by
      unfold S
      rw [card_erase_of_mem (by simp [G.loopless]), card_sdiff_of_subset (subset_univ _),
        card_univ, Fintype.card_fin]
    have d (y) (hy : y ∈ S) : q + 1 + r ≤ (G.red y ∩ S).card := by
      obtain ⟨hne, hmem⟩ := mem_erase.mp hy
      have hvy := (mem_sdiff.mp hmem).2
      have he : G.red y ∩ S = G.red y \ G.red v := by
        ext z
        simp only [S, mem_inter, mem_erase, mem_sdiff, mem_univ, true_and]
        exact ⟨fun p => ⟨p.1, p.2.2⟩, fun p =>
          ⟨p.1, fun e => hvy (G.symm.mp (e ▸ p.1 : v ∈ G.red y)), p.2⟩⟩
      rw [he]
      have := G.book hne.symm hvy
      have := card_union_add_card_inter (G.red v) (G.red y)
      have hc := card_sdiff_add_card_inter (G.red y) (G.red v)
      rw [inter_comm] at hc
      omega
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < S.card by omega)
    have hw := G.walks hy (inter_subset_left (s₁ := G.red y) (s₂ := S))
    have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => q + 1)
      (g := fun z => (G.red z ∩ S).card) fun z hz => by
        have := d z (mem_inter.mp hz).2
        omega
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
    have hm := Nat.mul_le_mul_right q (d y hy)
    have : S.card < q^2 + q + r := by omega
    nlinarith only [this, hw, hl, hm, Nat.mul_le_mul_left r (show 1 ≤ q by omega)]
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have hl := sum_le_sum (s := G.red x) (f := fun _ => q + 1)
    (g := fun y => (G.red y).card) fun y _ => lower y
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  refine le_antisymm ?_ (lower x)
  by_contra! h
  nlinarith [Nat.mul_le_mul_left q (show q + 2 ≤ (G.red x).card by omega)]

/-- At the indicated order, the book and star problems have the same regular witnesses. -/
theorem c4_book_star_regular_equiv (q n : ℕ) (hq : 3 ≤ q)
    (_lower : q^2 - q - 1 ≤ n) (upper : n ≤ q^2 - 2) :
    let N := n + 2 * q + 2
    (Nonempty (C4BookGraph N n) ↔ Nonempty (C4RegularGraph N (q + 1))) ∧
    (Nonempty (C4StarGraph N (n + q + 1)) ↔ Nonempty (C4RegularGraph N (q + 1))) := by
  intro N
  have gap : N = n + 2 * q + 2 := rfl
  have order : N ≤ n + 2 * (q + 1) := by omega
  have reg : Nonempty (C4BookGraph N n) → Nonempty (C4RegularGraph N (q + 1)) := by
    rintro ⟨G⟩
    exact ⟨⟨G.red, G.loopless, G.symm, G.c4, G.degree_at_gap_two gap hq upper⟩⟩
  refine ⟨⟨reg, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨G⟩
    exact ⟨bookOfDegree G.red G.loopless G.symm G.c4 (fun x => (G.degree x).ge) order⟩
  · rintro ⟨G⟩
    apply reg
    exact ⟨bookOfDegree G.red G.loopless G.symm G.c4 (fun x => by
      have := G.star x
      omega) order⟩
  · rintro ⟨G⟩
    exact ⟨⟨G.red, G.loopless, G.symm, G.c4, fun x => by rw [G.degree]; omega⟩⟩

/-- Odd order and odd degree contradict the handshake identity. -/
theorem r_c4_book_even_parity_le (q t : ℕ) (even : Even q) (hq : 4 ≤ q)
    (odd : Odd t) (_ht : 1 ≤ t) (htq : t ≤ q - 3) :
    C4BookGraph (q^2 + q + 2 + t) (q^2 - q + t) → False := by
  intro G
  have := Nat.le_self_pow (by decide : 2 ≠ 0) q
  have eq := (c4_book_star_regular_equiv q (q^2 - q + t) (by omega)
    (by omega) (by omega)).1
  rw [show q^2 - q + t + 2 * q + 2 = q^2 + q + 2 + t by omega] at eq
  obtain ⟨R⟩ := eq.mp ⟨G⟩
  let B := bookOfDegree (n := q^2 - q + t) R.red R.loopless R.symm R.c4
    (fun x => (R.degree x).ge) (by omega)
  obtain ⟨k, hk⟩ := B.even_sum univ
  simp only [inter_univ, B, bookOfDegree, R.degree, sum_const, nsmul_eq_mul,
    Nat.cast_id, card_univ, Fintype.card_fin] at hk
  have he : Even ((q^2 + q + 2 + t) * (q + 1)) := ⟨k, hk⟩
  simp [Nat.even_mul, Nat.even_add, Nat.even_pow, even, Nat.not_even_iff_odd.mpr odd] at he

/-- The first odd offset gives the even-parameter book bound. -/
theorem r_c4_book_frs7_even_le (q : ℕ) (even : Even q) (hq : 4 ≤ q) :
    C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False :=
  r_c4_book_even_parity_le q 1 even hq (by decide) (by decide) (by omega)

namespace C4RegularGraph

open Matrix

/-- A real projection has natural trace. -/
private theorem trace_projection (P : Matrix (Fin N) (Fin N) ℝ) (hp : P * P = P) :
    ∃ a : ℕ, P.trace = a := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  exact ⟨_, P.trace_toLin'_eq.symm.trans (LinearMap.IsIdempotentElem.isProj_range _ h).trace⟩

/-- If A² acts as k on the range of a commuting projection P, then
(P + AP/√k)/2 projects onto the positive root there. Its integral trace
forces √k to be rational whenever twice the trace of AP is a nonzero integer. -/
private theorem square_of_trace (A P : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) (hk : 0 < k)
    (hp : P * P = P) (comm : P * A = A * P) (act : A * A * P = (k : ℝ) • P)
    (z : ℤ) (nz : z ≠ 0) (ht : 2 * (A * P).trace = z) : IsSquare k := by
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
  rw [trace_smul, trace_add, ha, smul_eq_mul, trace_smul, smul_eq_mul] at hb
  have rel : s * (4 * (b : ℝ) - 2 * a) = z := by
    field_simp at hb
    linarith
  have hd : 4 * (b : ℝ) - 2 * a ≠ 0 := by
    intro he
    rw [he, mul_zero] at rel
    exact nz (by exact_mod_cast rel.symm)
  by_contra hn
  apply (irrational_sqrt_natCast_iff.mpr hn).ne_rat
    ((z : ℚ) / (4 * (b : ℚ) - 2 * a))
  push_cast
  exact (eq_div_iff hd).mpr rel

/-- On the −1 eigenspace of M, A² acts as q + 1. On the +1 eigenspace
orthogonal to the constants, A² acts as q − 1. Both traces of A are nonzero. -/
private theorem incompatible_traces (order : N = q^2 + q + 2) (hq : 4 ≤ q)
    (A M J : Matrix (Fin N) (Fin N) ℝ)
    (aa : A * A = (q : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + J - M)
    (mm : M * M = 1) (mj : M * J = J) (jm : J * M = J)
    (jj : J * J = (N : ℝ) • J)
    (aj : A * J = ((q : ℝ) + 1) • J) (ja : J * A = ((q : ℝ) + 1) • J)
    (ta : A.trace = 0) (tj : J.trace = N) (tam : (A * M).trace = N) : False := by
  have large : 2 * (q + 1) < N := by nlinarith
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have ma : M * A = A * M := by
    have h : (A * A) * A = A * (A * A) := mul_assoc _ _ _
    rw [aa, sub_mul, add_mul, Matrix.smul_mul, one_mul, ja,
      mul_sub, mul_add, Matrix.mul_smul, mul_one, aj] at h
    exact sub_right_inj.mp h
  let P := (1/2 : ℝ) • (1 - M)
  have mp : M * P = -P := by
    unfold P
    rw [Matrix.mul_smul, mul_sub, mul_one, mm]
    module
  have jp : J * P = 0 := by
    unfold P
    rw [Matrix.mul_smul, mul_sub, mul_one, jm, sub_self, smul_zero]
  have pp : P * P = P := by
    change ((1/2 : ℝ) • (1 - M)) * P = P
    rw [Matrix.smul_mul, sub_mul, one_mul, mp]
    module
  have pa : P * A = A * P := by
    unfold P
    rw [Matrix.smul_mul, sub_mul, one_mul, ma, Matrix.mul_smul, mul_sub, mul_one]
  have ap : A * A * P = ((q + 1 : ℕ) : ℝ) • P := by
    rw [aa, sub_mul, add_mul, Matrix.smul_mul, one_mul, jp, mp, Nat.cast_add, Nat.cast_one]
    module
  have tp : 2 * (A * P).trace = -(N : ℝ) := by
    unfold P
    rw [Matrix.mul_smul, mul_sub, mul_one, trace_smul, trace_sub, ta, tam, smul_eq_mul]
    ring
  have plus := square_of_trace A P (q + 1) (by omega) pp pa ap (-(N : ℤ))
    (by omega) (by push_cast; exact tp)
  let Q := 1 - P - (N : ℝ)⁻¹ • J
  have mq : M * Q = Q := by
    unfold Q
    rw [mul_sub, mul_sub, mul_one, mp, Matrix.mul_smul, mj]
    unfold P
    module
  have jq : J * Q = 0 := by
    unfold Q
    rw [mul_sub, mul_sub, mul_one, jp, Matrix.mul_smul, jj, smul_smul,
      inv_mul_cancel₀ hn, one_smul, sub_zero, sub_self]
  have pq : P * Q = 0 := by
    unfold P
    rw [Matrix.smul_mul, sub_mul, one_mul, mq, sub_self, smul_zero]
  have qq : Q * Q = Q := by
    change (1 - P - (N : ℝ)⁻¹ • J) * Q = Q
    rw [sub_mul, sub_mul, one_mul, pq, Matrix.smul_mul, jq, smul_zero, sub_zero, sub_zero]
  have qa : Q * A = A * Q := by
    unfold Q
    rw [sub_mul, sub_mul, one_mul, pa, Matrix.smul_mul, ja,
      mul_sub, mul_sub, mul_one, Matrix.mul_smul A (N : ℝ)⁻¹ J, aj]
  have aq : A * A * Q = ((q - 1 : ℕ) : ℝ) • Q := by
    rw [aa, sub_mul, add_mul, Matrix.smul_mul, one_mul, jq, mq,
      Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
    module
  have tq : 2 * (A * Q).trace = (N : ℝ) - 2 * (q + 1 : ℝ) := by
    unfold Q
    rw [mul_sub, mul_sub, mul_one, Matrix.mul_smul A (N : ℝ)⁻¹ J, aj, trace_sub, trace_sub,
      ta, trace_smul, trace_smul, tj, smul_eq_mul, smul_eq_mul,
      mul_left_comm (N : ℝ)⁻¹, inv_mul_cancel₀ hn]
    linarith
  have minus := square_of_trace A Q (q - 1) (by omega) qq qa aq
    ((N : ℤ) - 2 * (q + 1)) (by omega) (by push_cast; exact tq)
  obtain ⟨a, ha⟩ := minus
  obtain ⟨b, hb⟩ := plus
  have hab : a < b := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have ha0 : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    subst a
    simp at ha
    omega
  have := Nat.mul_le_mul hab hab
  nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega)]

/-- Odd degree leaves a neighbor outside all triangles through x.
Counting all two-step walks shows that this is the only missed vertex. -/
theorem missed_neighbor (G : C4RegularGraph N (q + 1)) (order : N = q^2 + q + 2)
    (even : Even q) (x : Fin N) :
    ∃ y ∈ G.red x, (G.red y ∩ G.red x).card = 0 ∧
      ∀ z, z ≠ x → z ≠ y → (G.red z ∩ G.red x).card = 1 := by
  let B := bookOfDegree (n := N) G.red G.loopless G.symm G.c4
    (fun x => (G.degree x).ge) (by omega)
  let c (z) := (G.red z ∩ G.red x).card
  have ne (z) (hz : z ∈ G.red x) : z ≠ x := by rintro rfl; exact G.loopless z hz
  have missed : ∃ y ∈ G.red x, c y = 0 := by
    by_contra! h
    have one (z) (hz : z ∈ G.red x) : c z = 1 :=
      le_antisymm (G.c4 (ne z hz)) (Nat.pos_of_ne_zero (h z hz))
    obtain ⟨k, hk⟩ := B.even_sum (G.red x)
    change ∑ z ∈ G.red x, c z = k + k at hk
    rw [sum_const_nat one, G.degree, mul_one] at hk
    obtain ⟨m, hm⟩ := even
    omega
  obtain ⟨y, hy, zero⟩ := missed
  refine ⟨y, hy, zero, ?_⟩
  have total : ∑ z, c z = (q + 1) * (q + 1) := by
    have h := B.exchange univ (G.red x)
    simp only [inter_univ] at h
    change (∑ z ∈ G.red x, (G.red z).card) = ∑ z, c z at h
    rw [← h, sum_const_nat (fun z _ => G.degree z), G.degree]
  have hy' := mem_erase.mpr ⟨ne y hy, mem_univ y⟩
  have cx : c x = q + 1 := by simp [c, G.degree]
  rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ _ hy', cx, zero] at total
  have cap : ∀ z ∈ (univ.erase x).erase y, c z ≤ 1 :=
    fun z hz => G.c4 (mem_erase.mp (mem_erase.mp hz).2).1
  have sat : ∑ z ∈ (univ.erase x).erase y, c z = ∑ _z ∈ (univ.erase x).erase y, 1 := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_erase_of_mem hy',
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    have : (q + 1) * (q + 1) = q^2 + 2 * q + 1 := by ring
    omega
  exact fun z hzx hzy => (sum_eq_sum_iff_of_le cap).mp sat z
    (mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩)

/-- The unique missed pairs give the matching term in the square of the
adjacency matrix. The matching edges themselves are red. -/
theorem impossible (G : C4RegularGraph N (q + 1)) (order : N = q^2 + q + 2)
    (even : Even q) (hq : 4 ≤ q) : False := by
  choose m edge missed hit using G.missed_neighbor order even
  have ne (x) : m x ≠ x := by
    intro h
    have hx := edge x
    rw [h] at hx
    exact G.loopless x hx
  have inv : Function.Involutive m := by
    intro x
    by_contra h
    have hc := hit (m x) x (ne x).symm (Ne.symm h)
    rw [inter_comm, missed] at hc
    contradiction
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun x y => if y ∈ G.red x then 1 else 0
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun x y => if m x = y then 1 else 0
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => 1
  have mulM (B : Matrix (Fin N) (Fin N) ℝ) (x y) : (B * M) x y = B x (m y) := by
    simp only [Matrix.mul_apply, M, of_apply, inv.eq_iff, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  have mulA (B : Matrix (Fin N) (Fin N) ℝ) (x y) :
      (B * A) x y = ∑ z ∈ G.red y, B x z := by
    simp only [Matrix.mul_apply, A, of_apply, G.symm (y := y), mul_ite, mul_one, mul_zero,
      ← sum_filter, filter_mem_eq_inter, univ_inter]
  apply incompatible_traces order hq A M J
  · ext x y
    rw [mulA]
    simp only [A, of_apply, sum_boole, filter_mem_eq_inter, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J, M]
    by_cases h : x = y
    · subst y
      simp [ne, G.degree]
    by_cases he : m x = y
    · subst y
      simp [h, missed]
    simp [h, he, hit x y (Ne.symm h) (Ne.symm he)]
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
    simp [Matrix.mul_apply, A, J, G.degree]
  · ext x y
    rw [mulA]
    simp [J, G.degree]
  · simp [Matrix.trace, A, G.loopless]
  · simp [Matrix.trace, J]
  · simp [Matrix.trace, mulM, A, edge]

end C4RegularGraph

/-- At the preceding even order, the regular branch is impossible as well. -/
theorem c4_regular_frs7_even_impossible (q : ℕ) (even : Even q) (hq : 4 ≤ q) :
    C4RegularGraph (q^2 + q + 2) (q + 1) → False :=
  fun G => G.impossible rfl even hq
