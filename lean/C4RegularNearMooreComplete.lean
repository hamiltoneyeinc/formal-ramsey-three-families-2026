import InfiniteC4Books
import C4OddBooks
import C4RegularParity
import C4FRS7CompleteResolution

/-! Regular four-cycle-free graphs at the first three orders above q² + q. -/

open Finset Matrix
noncomputable section

variable {N q : ℕ}

private theorem projection_trace (P : Matrix (Fin N) (Fin N) ℝ) (hp : P * P = P) :
    ∃ b : ℕ, P.trace = b := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace]
  exact ⟨_, rfl⟩

/-- The positive eigenspace has integral dimension b. Keeping its multiplicity
in the trace equation gives both divisibility and a parity constraint. -/
theorem square_of_trace_div (A R : Matrix (Fin N) (Fin N) ℝ) (k a : ℕ) (z : ℤ)
    (hRR : R * R = R) (hRA : R * A = A * R) (hAA : A * A * R = (k : ℝ) • R)
    (ha : R.trace = a) (hz : 2 * (A * R).trace = z) (hne : z ≠ 0) :
    ∃ s b : ℕ, 1 ≤ s ∧ s ^ 2 = k ∧ (s : ℤ) * (4 * (b : ℤ) - 2 * (a : ℤ)) = z := by
  have hAR : A * R * R = A * R := by rw [mul_assoc, hRR]
  have hRA' : R * (A * R) = A * R := by rw [← mul_assoc, hRA, hAR]
  have hsq : A * R * (A * R) = (k : ℝ) • R := by
    rw [mul_assoc, hRA', ← mul_assoc, hAA]
  have hk : 0 < k := by
    by_contra! h
    have hn : IsNilpotent (A * R) := ⟨2, by rw [sq, hsq, Nat.eq_zero_of_le_zero h,
      Nat.cast_zero, zero_smul]⟩
    rw [(Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero, mul_zero] at hz
    exact hne (by exact_mod_cast hz.symm)
  let r := Real.sqrt k
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne'
  let B := r⁻¹ • (A * R)
  have hBB : B * B = R := by
    have hr2 : r ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
    dsimp [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul,
      ← hr2, show r⁻¹ * r⁻¹ * r ^ 2 = 1 by field_simp, one_smul]
  have hBR : B * R = B := by dsimp [B]; rw [Matrix.smul_mul, hAR]
  have hRB : R * B = B := by dsimp [B]; rw [Matrix.mul_smul, hRA']
  obtain ⟨b, hb⟩ := projection_trace ((1/2 : ℝ) • (R + B)) (by
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, hRR, hRB, hBR, hBB]
    module)
  dsimp [B] at hb
  rw [trace_smul, trace_add, ha, trace_smul, smul_eq_mul, smul_eq_mul] at hb
  let d : ℤ := 4 * (b : ℤ) - 2 * (a : ℤ)
  have hd : r * (d : ℝ) = z := by
    dsimp [d]
    push_cast
    field_simp at hb
    linarith
  have hsqk : IsSquare k := by
    by_contra h
    have hd0 : (d : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hd
      exact hne (by exact_mod_cast hd.symm)
    exact (irrational_sqrt_natCast_iff.mpr h).ne_rational z d ((eq_div_iff hd0).2 hd)
  obtain ⟨s, hs⟩ := hsqk
  rw [← sq] at hs
  have hr' : r = (s : ℝ) := by
    dsimp [r]
    rw [hs, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  rw [hr'] at hd
  refine ⟨s, b, Nat.one_le_iff_ne_zero.mpr ?_, hs.symm, ?_⟩
  · rintro rfl
    simp [hs] at hk
  · change (s : ℤ) * d = z
    exact_mod_cast hd

namespace NearMoore

private abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

private def J (N : ℕ) : Mat N := Matrix.of fun _ _ => 1

private theorem trace_J : (J N).trace = N := by
  simp [J, Matrix.trace]

private theorem mul_J : J N * J N = (N : ℝ) • J N := by
  ext i j
  simp [J, Matrix.mul_apply]

variable (G : C4RegularGraph N (q + 1))

private def adj : Mat N := Matrix.of fun i j => if j ∈ G.red i then 1 else 0

private def misses : Mat N :=
  Matrix.of fun i j => if j ∈ OddBooks.missed G.red i then 1 else 0

private theorem miss_count {t : ℕ} (hN : N = q ^ 2 + q + 1 + t) (x : Fin N) :
    (OddBooks.missed G.red x).card = t := by
  let B : OddBooks.Regular (Fin N) q := ⟨G.red, G.loopless, G.symm, G.c4, G.degree⟩
  exact B.miss_count (by rw [Fintype.card_fin, hN]; ring) x

private theorem trace_adj : (adj G).trace = 0 := by
  simp [adj, Matrix.trace, G.loopless]

private theorem adj_J : adj G * J N = ((q : ℝ) + 1) • J N := by
  ext i j
  simp [Matrix.mul_apply, adj, J, G.degree]

private theorem J_adj : J N * adj G = ((q : ℝ) + 1) • J N := by
  have ht : (adj G)ᵀ = adj G := by
    ext x y
    simp only [Matrix.transpose_apply, adj, Matrix.of_apply, G.symm (x := y) (y := x)]
  simpa only [transpose_mul, ht, transpose_smul, show (J N)ᵀ = J N by rfl] using
    congrArg Matrix.transpose (adj_J G)

/-- A missing pair accounts for exactly one missing off-diagonal walk. -/
private theorem adj_square : adj G * adj G = (q : ℝ) • (1 : Mat N) + J N - misses G := by
  ext x y
  have hxy : (adj G * adj G) x y = ((G.red y ∩ G.red x).card : ℝ) := by
    rw [Matrix.mul_apply]
    have hset : G.red y ∩ G.red x = univ.filter (fun z => z ∈ G.red y ∧ z ∈ G.red x) := by
      ext z
      simp
    rw [hset, ← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    simp only [adj, Matrix.of_apply, G.symm (x := z) (y := y)]
    by_cases h : z ∈ G.red y <;> simp [h]
  rw [hxy]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, J, misses, Matrix.of_apply, OddBooks.mem_missed]
  by_cases he : x = y
  · subst y
    simp [G.degree]
  · have hyx : y ≠ x := Ne.symm he
    have hc := G.c4 hyx
    rcases Nat.eq_zero_or_pos (G.red y ∩ G.red x).card with h | h
    · simp [he, hyx, h]
    · simp [he, hyx, show (G.red y ∩ G.red x).card = 1 by omega]

/-- Projection off the constant vectors, shared by both orders. -/
private def D (N : ℕ) : Mat N := 1 - (N : ℝ)⁻¹ • J N

private theorem centered (hN : 0 < N) :
    J N * D N = 0 ∧ D N * D N = D N ∧ D N * adj G = adj G * D N ∧
    (D N).trace = (N : ℝ) - 1 ∧ (adj G * D N).trace = -((q : ℝ) + 1) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hj : J N * D N = 0 := by
    rw [D, mul_sub, mul_one, Matrix.mul_smul, mul_J, smul_smul, inv_mul_cancel₀ hn,
      one_smul, sub_self]
  refine ⟨hj, ?_, ?_, ?_, ?_⟩
  · rw [show D N * D N = (1 - (N : ℝ)⁻¹ • J N) * D N from rfl, sub_mul, one_mul,
      Matrix.smul_mul, hj, smul_zero, sub_zero]
  · rw [D, sub_mul, one_mul, Matrix.smul_mul, J_adj, mul_sub, mul_one, Matrix.mul_smul, adj_J]
  · rw [D, trace_sub, trace_one, Fintype.card_fin, trace_smul, trace_J, smul_eq_mul,
      inv_mul_cancel₀ hn]
  · rw [D, mul_sub, mul_one, Matrix.mul_smul, adj_J, trace_sub, trace_adj,
      trace_smul, trace_smul, trace_J, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

/-- Cancelling 2 in the trace equation gives s ∣ d, hence s ∣ (d - s²). -/
private theorem root_bound {s a b d t : ℕ} (ht : 0 < t) (hd : s ^ 2 + t = d)
    (hz : (s : ℤ) * (4 * (b : ℤ) - 2 * (a : ℤ)) = -(2 * (d : ℤ))) : s ≤ t := by
  apply Nat.le_of_dvd ht
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(a : ℤ) - 2 * b - s, ?_⟩
  have h : (s : ℤ) ^ 2 + t = d := by exact_mod_cast hd
  linarith

private theorem first_walks (order : N = q ^ 2 + q + 1) (x : Fin N) :
    (∑ y ∈ G.red x, (G.red y).card) = (q + 1) ^ 2 ∧
    (q + 1) ^ 2 = (q + 1) + (N - 1) ∧
    ∀ z ≠ x, (G.red z ∩ G.red x).card = 1 := by
  refine ⟨by simp [G.degree, sq], by rw [order, Nat.add_sub_cancel]; ring, ?_⟩
  intro z hzx
  have h := Finset.card_eq_zero.mp (miss_count G (t := 0) order x)
  have hn : (G.red z ∩ G.red x).card ≠ 0 := by
    intro hz
    have hm := (OddBooks.mem_missed (R := G.red)).mpr ⟨hzx, hz⟩
    simp [h] at hm
  exact le_antisymm (G.c4 hzx) (Nat.one_le_iff_ne_zero.mpr hn)

include G in
private theorem first_layer (hq : 2 ≤ q) (order : N = q ^ 2 + q + 1) : False := by
  have hm : misses G = 0 := by
    ext x y
    by_cases h : y = x
    · simp [misses, OddBooks.mem_missed, h]
    · simp only [misses, Matrix.of_apply, OddBooks.mem_missed, (first_walks G order x).2.2 y h]
      simp
  have hn : 1 ≤ N := by omega
  obtain ⟨hj, hD, hc, ha, hz⟩ := centered G hn
  have hs : adj G * adj G * D N = (q : ℝ) • D N := by
    rw [adj_square, hm, sub_zero, add_mul, Matrix.smul_mul, one_mul, hj, add_zero]
  obtain ⟨s, b, _, hk, hb⟩ := square_of_trace_div (adj G) (D N) q (N - 1)
    (-(2 * (↑(q + 1 : ℕ) : ℤ))) hD hc hs
    (by rw [ha, Nat.cast_sub hn, Nat.cast_one]) (by rw [hz]; push_cast; ring) (by omega)
  have h := root_bound (t := 1) (by decide) (by rw [hk]) hb
  nlinarith

private theorem matching (order : N = q ^ 2 + q + 2) :
    ∃ m : Fin N → Fin N, (∀ x, OddBooks.missed G.red x = {m x}) ∧
      (∀ x, m x ≠ x) ∧ Function.Involutive m := by
  choose m hm using fun x => Finset.card_eq_one.mp (miss_count G (t := 1) order x)
  have hmem (x) : m x ∈ OddBooks.missed G.red x := by rw [hm]; exact mem_singleton_self _
  refine ⟨m, hm, fun x => (OddBooks.mem_missed.mp (hmem x)).1, fun x => ?_⟩
  have h := OddBooks.miss_symm.mp (hmem x)
  rw [hm, mem_singleton] at h
  exact h.symm

private def redCount (m : Fin N → Fin N) : ℕ := #{x | m x ∈ G.red x}

private theorem matching_matrix (m : Fin N → Fin N)
    (hm : ∀ x, OddBooks.missed G.red x = {m x}) (hf : ∀ x, m x ≠ x)
    (hi : Function.Involutive m) :
    misses G * misses G = 1 ∧ misses G * J N = J N ∧ J N * misses G = J N ∧
    misses G * adj G = adj G * misses G ∧ (misses G).trace = 0 ∧
    (adj G * misses G).trace = (redCount G m : ℝ) := by
  have row (X : Mat N) (i j) : (misses G * X) i j = X (m i) j := by
    simp [Matrix.mul_apply, misses, hm]
  have hJ : misses G * J N = J N := by ext i j; rw [row]; rfl
  refine ⟨?_, hJ, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [row]
    simp [misses, hm, hi i, Matrix.one_apply, eq_comm]
  · have ht : (misses G)ᵀ = misses G := by
      ext i j
      simp only [transpose_apply, misses, Matrix.of_apply, OddBooks.miss_symm (x := j) (y := i)]
    simpa only [transpose_mul, ht, show (J N)ᵀ = J N by rfl] using congrArg Matrix.transpose hJ
  · have h : (q : ℝ) • (1 : Mat N) + J N - adj G * adj G = misses G := by
      rw [adj_square, sub_sub_cancel]
    rw [← h, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, one_mul, Matrix.mul_smul,
      mul_one, J_adj, adj_J, mul_assoc]
  · simp [Matrix.trace, misses, hm, Ne.symm (hf _)]
  · rw [Matrix.trace_mul_comm]
    unfold redCount
    rw [← sum_boole]
    refine sum_congr rfl fun x _ => ?_
    simp only [diag_apply, row, adj, Matrix.of_apply, G.symm (x := m x) (y := x)]

private theorem even_red (order : N = q ^ 2 + q + 2) (he : Even q)
    (m : Fin N → Fin N) (hm : ∀ x, OddBooks.missed G.red x = {m x}) :
    redCount G m = N := by
  have h (x) : m x ∈ G.red x := by
    obtain ⟨y, hy, hzero, _⟩ := G.missed_neighbor order he x
    have hne : y ≠ x := fun hyx => G.loopless x (hyx ▸ hy)
    have hmem := (OddBooks.mem_missed (R := G.red)).mpr ⟨hne, hzero⟩
    rw [hm, mem_singleton] at hmem
    rwa [← hmem]
  simp [redCount, h]

private def TraceLaw (k a : ℕ) (z : ℤ) : Prop :=
  z ≠ 0 → ∃ s b : ℕ, 1 ≤ s ∧ s ^ 2 = k ∧ (s : ℤ) * (4 * (b : ℤ) - 2 * (a : ℤ)) = z

/-- Split the centered space into the two eigenspaces of the matching. -/
private theorem paired_traces (order : N = q ^ 2 + q + 2) (hq : 2 ≤ q)
    (m : Fin N → Fin N) (hm : ∀ x, OddBooks.missed G.red x = {m x})
    (hf : ∀ x, m x ≠ x) (hi : Function.Involutive m) :
    TraceLaw (q + 1) (N / 2) (-(redCount G m : ℤ)) ∧
    TraceLaw (q - 1) (N / 2 - 1) ((redCount G m : ℤ) - 2 * ↑(q + 1 : ℕ)) := by
  obtain ⟨hMM, hMJ, hJM, hMA, hM, ht⟩ := matching_matrix G m hm hf hi
  obtain ⟨hJD, hDD, hDA, hD, hAD⟩ := centered G (by omega)
  have he : Even N := by
    rw [order, show q ^ 2 + q + 2 = q * (q + 1) + 2 by ring]
    exact (Nat.even_mul_succ_self q).add (by decide)
  have hn : (N : ℝ) = 2 * ↑(N / 2 : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp he)).symm
  let P := (1/2 : ℝ) • (1 - misses G)
  have hMP : misses G * P = -P := by
    dsimp [P]
    rw [Matrix.mul_smul, mul_sub, mul_one, hMM]
    module
  have hPP : P * P = P := by
    change ((1/2 : ℝ) • (1 - misses G)) * P = P
    rw [Matrix.smul_mul, sub_mul, one_mul, hMP]
    module
  have hPA : P * adj G = adj G * P := by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, one_mul, hMA, mul_sub, mul_one]
  have hJP : J N * P = 0 := by
    dsimp [P]
    rw [Matrix.mul_smul, mul_sub, mul_one, hJM, sub_self, smul_zero]
  have hPJ : P * J N = 0 := by
    dsimp [P]
    rw [Matrix.smul_mul, sub_mul, one_mul, hMJ, sub_self, smul_zero]
  have hP : P.trace = ↑(N / 2 : ℕ) := by
    dsimp [P]
    rw [trace_smul, trace_sub, trace_one, Fintype.card_fin, hM, smul_eq_mul, hn]
    ring
  have hAP : 2 * (adj G * P).trace = -(redCount G m : ℝ) := by
    dsimp [P]
    rw [Matrix.mul_smul, mul_sub, mul_one, trace_smul, trace_sub, trace_adj, ht, smul_eq_mul]
    ring
  constructor
  · apply square_of_trace_div (adj G) P _ _ _ hPP hPA _ hP
    · simpa only [Int.cast_neg, Int.cast_natCast] using hAP
    · rw [adj_square, sub_mul, add_mul, Matrix.smul_mul, one_mul, hJP, hMP,
        Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_zero, sub_neg_eq_add]
  let Q := D N - P
  have hMQ : misses G * Q = Q := by
    dsimp [Q]
    rw [mul_sub, hMP, D, mul_sub, mul_one, Matrix.mul_smul, hMJ]
    dsimp [P]
    module
  have hQQ : Q * Q = Q := by
    have hDP : D N * P = P := by
      rw [D, sub_mul, one_mul, Matrix.smul_mul, hJP, smul_zero, sub_zero]
    have hPD : P * D N = P := by
      rw [D, mul_sub, mul_one, Matrix.mul_smul, hPJ, smul_zero, sub_zero]
    dsimp [Q]
    rw [sub_mul, mul_sub, mul_sub, hDD, hDP, hPD, hPP, sub_self, sub_zero]
  have hQA : Q * adj G = adj G * Q := by
    dsimp [Q]
    rw [sub_mul, hDA, hPA, mul_sub]
  have hJQ : J N * Q = 0 := by
    dsimp [Q]
    rw [mul_sub, hJD, hJP, sub_zero]
  apply square_of_trace_div (adj G) Q _ _ _ hQQ hQA
  · rw [adj_square, sub_mul, add_mul, Matrix.smul_mul, one_mul, hJQ, hMQ,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_smul, one_smul, add_zero]
  · dsimp [Q]
    rw [trace_sub, hD, hP, hn, Nat.cast_sub (by omega : 1 ≤ N / 2), Nat.cast_one]
    ring
  · dsimp [Q]
    rw [mul_sub, trace_sub, hAD]
    push_cast
    linarith

private theorem odd_traces {t : ℕ} (order : N = q ^ 2 + q + 2) (hq : 2 ≤ q) (ho : Odd q)
    (hp : TraceLaw (q + 1) (N / 2) (-(t : ℤ)))
    (hm : TraceLaw (q - 1) (N / 2 - 1) ((t : ℤ) - 2 * ↑(q + 1 : ℕ))) :
    t = 0 ∧ q = 5 := by
  have hodd := Nat.odd_iff.mp ho
  have ht : t = 0 := by
    by_contra ht
    obtain ⟨s, b, hs, hs2, hb⟩ := hp (by omega)
    have ht' : t = 2 * (q + 1) := by
      by_contra h
      obtain ⟨u, _, hu, hu2, _⟩ := hm (by omega)
      have hdiff : u ^ 2 + 2 = s ^ 2 := by omega
      have hus : u < s := by nlinarith only [hdiff]
      have hgap := Nat.pow_le_pow_left (show u + 1 ≤ s from hus) 2
      linarith only [hdiff, hgap, hu]
    have hc : 4 * (b : ℤ) - 2 * ↑(N / 2 : ℕ) = -(2 * (s : ℤ)) := by
      apply mul_left_cancel₀ (show (s : ℤ) ≠ 0 by omega)
      rw [hb, ht', ← hs2]
      push_cast
      ring
    have he : Even (s ^ 2) := Nat.even_iff.mpr (by omega)
    obtain ⟨r, hr⟩ := (Nat.even_pow.mp he).1
    -- N / 2 is odd, whereas the trace equation makes it even.
    have hn : N = 4 * (q * r ^ 2) + 2 := by
      calc
        N = q * (q + 1) + 2 := by rw [order]; ring
        _ = _ := by rw [← hs2, hr]; ring
    omega
  refine ⟨ht, ?_⟩
  subst t
  obtain ⟨s, b, hs, hs2, hb⟩ := hm (by omega)
  rw [Int.natCast_zero, zero_sub] at hb
  have h := root_bound (t := 2) (by decide) (by omega) hb
  interval_cases s <;> norm_num at hs2 <;> omega

private theorem second_layer (order : N = q ^ 2 + q + 2) (hq : 2 ≤ q) :
    q = 5 ∧ ∀ x, ∀ y ∈ OddBooks.missed G.red x, y ∉ G.red x := by
  by_cases h4 : Even q ∧ 4 ≤ q
  · subst N
    exact (c4_regular_frs7_even_impossible q h4.1 h4.2 G).elim
  obtain ⟨m, hm, hf, hi⟩ := matching G order
  obtain ⟨hp, hq'⟩ := paired_traces G order hq m hm hf hi
  by_cases he : Even q
  · exfalso
    have hlt : ¬ 4 ≤ q := fun h => h4 ⟨he, h⟩
    have h2 : q = 2 := by have := Nat.even_iff.mp he; omega
    subst q
    rw [even_red G order he m hm] at hp
    obtain ⟨s, _, hs, hs2, _⟩ := hp (by omega)
    have : s < 2 := by nlinarith
    interval_cases s
    norm_num at hs2
  obtain ⟨ht, h5⟩ := odd_traces order hq (Nat.not_even_iff_odd.mp he) hp hq'
  refine ⟨h5, fun x y hy hred => ?_⟩
  rw [hm, mem_singleton] at hy
  subst y
  have hpos : 0 < redCount G m := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hred⟩⟩
  omega

end NearMoore

open NearMoore

theorem c4_regular_q2_q_1_impossible (q : ℕ) (hq : 2 ≤ q) :
    C4RegularGraph (q ^ 2 + q + 1) (q + 1) → False :=
  fun G => first_layer G hq rfl

theorem c4_regular_q2_q_2_forces_q5 (q : ℕ) (hq : 2 ≤ q)
    (G : C4RegularGraph (q ^ 2 + q + 2) (q + 1)) : q = 5 :=
  (second_layer G rfl hq).1

theorem c4_regular_q5_blue_matching (G : C4RegularGraph 32 6) :
    ∀ x : Fin 32, ∀ y ∈ OddBooks.missed G.red x, y ∉ G.red x :=
  (second_layer (q := 5) G rfl (by decide)).2

/-- Each blue pair has at most 19 common blue neighbors. Removing vertex 31
preserves this bound and brings the order down to the book threshold. -/
private theorem impossible_five (G : C4RegularGraph 32 6) : False := by
  let B : C4BookGraph 32 20 := {
    red := G.red
    loopless := G.loopless
    symm := G.symm
    c4 := G.c4
    pages := by
      intro x y hxy hblue
      apply (C4BookGraph.pages_iff G.loopless G.symm hxy hblue).2
      have hu := card_union_add_card_inter (G.red x) (G.red y)
      rw [G.degree, G.degree] at hu
      have := G.c4 hxy
      omega }
  obtain ⟨H⟩ := C4BookGraph.of_finset (N := 31) (n := 20) (univ.erase (31 : Fin 32))
    B.red (by simp) B.loopless B.symm B.c4 (by
      intro x _ y _ hxy hblue
      have hu := B.book hxy hblue
      rw [inter_erase, inter_univ]
      by_cases h : (31 : Fin 32) ∈ B.red x ∪ B.red y
      · have := card_erase_add_one h
        omega
      · rw [erase_eq_of_notMem h]
        omega)
  exact r_c4_book_sub0_le 5 (by decide) H

theorem c4_regular_q2_q_2_impossible (q : ℕ) (hq : 2 ≤ q) :
    C4RegularGraph (q ^ 2 + q + 2) (q + 1) → False := by
  intro G
  have h := c4_regular_q2_q_2_forces_q5 q hq G
  subst q
  exact impossible_five G

/-- The first two orders are excluded for every q ≥ 2. Only the third
exclusion needs the additional arithmetic hypotheses. -/
theorem c4_regular_three_layer_classification (q : ℕ) (hq : 2 ≤ q) :
    (C4RegularGraph (q ^ 2 + q + 1) (q + 1) → False) ∧
    (C4RegularGraph (q ^ 2 + q + 2) (q + 1) → False) ∧
    (4 ≤ q → q ≠ 11 → ¬ (Odd q ∧ IsSquare (q + 1)) →
      C4RegularGraph (q ^ 2 + q + 3) (q + 1) → False) := by
  refine ⟨c4_regular_q2_q_1_impossible q hq, c4_regular_q2_q_2_impossible q hq, ?_⟩
  intro h4 h11 hsq G
  have hqq : q ≤ q ^ 2 := by nlinarith
  have h := (c4_book_star_regular_equiv q (q ^ 2 - q + 1) (by omega) (by omega) (by omega)).1
  rw [show q ^ 2 - q + 1 + 2 * q + 2 = q ^ 2 + q + 3 by omega] at h
  obtain ⟨B⟩ := h.mpr ⟨G⟩
  exact r_c4_book_frs7_all_complete q h4 h11 hsq B

end
