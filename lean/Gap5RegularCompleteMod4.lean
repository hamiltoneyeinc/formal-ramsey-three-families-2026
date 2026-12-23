import UniversalRamsey
import Gap5SquaresAndUniform
import BookGeneralGapRegular

/-!
Regular gap-five book graphs. Outside the square case, cyclotomic descent
confines the unpaired eigenvalues to at most one squared magnitude.
Consequently the mixed trace is an integral multiple of the ordinary trace.
-/

open Finset UniversalCompass OddGapReg
open scoped IntermediateField

namespace GapFive
noncomputable section

set_option maxHeartbeats 1200000

open private Cycl Integers cosine integralGen fourth liftedSquare torsion smallOrder fifth fixedSquare
  pairedCount reciprocal orderBound from Gap5SquaresAndUniform
open private trace_basis OddGapReg.liftM lift_mul lift_trace lift_symm lift_square residual_eigen eigen_ne
  from BookGeneralGapRegular

local notation "L" => Cycl
local notation "O" => Integers

section Orders
variable {q t : ℕ} {z y : L}

private lemma orderLift (hq : 0 < q) (hz : IsPrimitiveRoot z q)
    (d : ℕ) (w : O) (e : z^d - 1 = 2*(w : L)) : q ∣ d*2 := by
  let x : O := ⟨z, hz.isIntegral hq⟩
  have a : x^d = 1 + 2*w := by
    apply Subtype.ext
    have co : ((2 : O) : L) = 2 := map_ofNat (integralClosure ℤ L).val 2
    push_cast [co]
    change z^d = _
    linear_combination e
  have b : (x^d)^q = 1 := by
    have hx : x^q = 1 := by apply Subtype.ext; push_cast; exact hz.pow_eq_one
    rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
  have c := torsion _ _ a q hq b
  rw [← pow_mul] at c
  apply hz.dvd_of_pow_eq_one
  exact congrArg (fun r : O => (r : L)) c

private lemma oddStep (hq : 0 < q) (hz : IsPrimitiveRoot z q) (odd : Odd q)
    (hy : y ∈ Algebra.adjoin ℤ ({z} : Set L)) (sq : y^2 = (t : L) - cosine z) :
    ∃ w : O, (t : L) - (cosine z ^ 2 - 2) = ((t : L) - cosine z)^2 + 4*(w : L) := by
  have cp := Nat.coprime_two_right.mpr odd
  obtain ⟨w, hw⟩ := liftedSquare hq z hz y hy t sq 2 (by decide) _
    (hz.pow_of_coprime 2 cp.symm) (Or.inl rfl)
  have c : cosine (z^2) = cosine z ^ 2 - 2 := by
    unfold cosine
    rw [← inv_pow]
    linear_combination -2 * mul_inv_cancel₀ (hz.ne_zero hq.ne')
  exact ⟨w, by rwa [c] at hw⟩

private lemma smallOrderThree (hq : 0 < q) (hz : IsPrimitiveRoot z q)
    (hy : y ∈ Algebra.adjoin ℤ ({z} : Set L)) (sq : y^2 = (t : L) - cosine z)
    (ht : t % 4 = 3) : cosine z = 0 ∨ z^6 = 1 := by
  let u := cosine z
  let x : O := ⟨z, hz.isIntegral hq⟩
  let v : O := ⟨u, (hz.isIntegral hq).add (hz.inv.isIntegral hq)⟩
  have co : ((2 : O) : L) = 2 := map_ofNat (integralClosure ℤ L).val 2
  have cf : ((4 : O) : L) = 4 := map_ofNat (integralClosure ℤ L).val 4
  have cfive : ((5 : O) : L) = 5 := map_ofNat (integralClosure ℤ L).val 5
  have zu : z*u = z^2+1 := by
    unfold u cosine
    rw [mul_add, mul_inv_cancel₀ (hz.ne_zero hq.ne'), pow_two]
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = 4*r+3 := ⟨t/4, by omega⟩
  rcases Nat.even_or_odd q with ev | od
  · obtain ⟨n, rfl⟩ := even_iff_two_dvd.mp ev
    rw [mul_comm 2 n] at hz hq
    rcases Nat.even_or_odd n with ne | no
    · exact Or.inl (fourth z _ y hy sq n (by omega) hz ne)
    have pn : z^n = -1 := (hz.pow hq rfl).eq_neg_one_of_two_right
    have cp : (2+n).Coprime (n*2) := Nat.Coprime.mul_right
      (Nat.coprime_add_self_left.mpr (Nat.coprime_two_left.mpr no))
      (Nat.coprime_two_right.mpr (by obtain ⟨j,hj⟩ := no; exact ⟨j+1,by omega⟩))
    have ha : IsPrimitiveRoot (-z^2) (n*2) := by simpa [pow_add,pn] using hz.pow_of_coprime _ cp
    obtain ⟨w,hw⟩ := liftedSquare hq z hz y hy _ sq 2 (by decide) _ ha (Or.inr rfl)
    have c : cosine (-z^2) = 2-u^2 := by
      unfold u cosine
      rw [inv_neg, ← inv_pow]
      linear_combination 2 * mul_inv_cancel₀ (hz.ne_zero hq.ne')
    rw [c] at hw
    push_cast at hw
    have a : u = 2*(4*(r : L)^2+5*r+(w : L)+2-(2*r+1)*u) := by
      unfold u at *
      linear_combination hw/2
    have dv := orderLift hq hz 2 (x*(4*(r : O)^2+5*r+w+2-(2*r+1)*v)-1) (by
      push_cast [co,cf,cfive]
      change z^2-1 = 2*(z*(4*(r : L)^2+5*r+(w : L)+2-(2*r+1)*u)-1)
      linear_combination z*a - zu)
    have dn : n ∣ 2 := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) dv
    have n1 := (Nat.coprime_two_right.mpr no).eq_one_of_dvd dn
    exact Or.inr ((hz.pow_eq_one_iff_dvd 6).mpr (by rw [n1]; decide))
  obtain ⟨w, hw⟩ := oddStep hq hz od hy sq
  push_cast at hw
  have a : u^2+u = 2*((2*r+2)*u-4*(r : L)^2-5*r-1-(w : L)) := by
    unfold u
    linear_combination -hw/2
  have dv := orderLift hq hz 6 ((x^2+x+1)*x^2*((2*r+2)*v-4*(r : O)^2-5*r-1-w)
      -x^5-2*x^4-2*x^3-2*x^2-x-1) (by
    push_cast [co,cf,cfive]
    change z^6-1 = 2*((z^2+z+1)*z^2*((2*r+2)*u-4*(r : L)^2-5*r-1-(w : L))
      -z^5-2*z^4-2*z^3-2*z^2-z-1)
    linear_combination (z^2+z+1)*z^2*a - (z^2+z+1)*(z*u+z^2+1+z)*zu)
  exact Or.inr ((hz.pow_eq_one_iff_dvd 6).mpr
    ((Nat.coprime_two_right.mpr od).dvd_of_dvd_mul_right dv))

-- When the cosine vanishes, the entire integral adjoin consists of a + b*z.
-- The rational part of a square is then a difference of two integer squares.
private lemma excludeFourth (ht : t % 4 = 2) (nz : z ≠ 0)
    (hy : y ∈ Algebra.adjoin ℤ ({z} : Set L)) (sq : y^2 = (t : L) - cosine z)
    (zero : cosine z = 0) : False := by
  have zz : z^2 = -1 := by
    unfold cosine at zero
    linear_combination z*zero - mul_inv_cancel₀ nz
  have span : ∃ a b : ℤ, y = a + b*z := by
    clear sq
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, 1, by simp [Set.mem_singleton_iff.mp hx]⟩
    | algebraMap a => exact ⟨a, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨a+c, b+d, by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨a*c-b*d, a*d+b*c, by push_cast; linear_combination (b : L)*d*zz⟩
  obtain ⟨a,b,rfl⟩ := span
  rw [zero, sub_zero] at sq
  have rel : ((t : ℤ)-a^2+b^2)^2 = -(2*a*b)^2 := by
    apply Int.cast_injective (α := L)
    push_cast
    have e : (t : L)-a^2+b^2 = 2*a*b*z := by linear_combination -sq + (b : L)^2*zz
    rw [e, mul_pow, zz, mul_neg_one]
  have realPart : (t : ℤ)-a^2+b^2 = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (2*a*b)]
  have rem (c : ℤ) : c^2 % 4 ≤ 1 := by
    rw [pow_two, Int.mul_emod]
    have l : 0 ≤ c % 4 := by omega
    have u : c % 4 ≤ 3 := by omega
    interval_cases c % 4 <;> decide
  have := rem a
  have := rem b
  omega

/-- For t congruent to two, only order one can be odd, and no order is a multiple of four. -/
theorem _root_.gap5_regular_mod4_eq1_odd_order_one (t d : ℕ) (ht : t % 4 = 2) (hd : 0 < d)
    (a y : ↥(algebraicClosure ℚ ℂ)) (ha : IsPrimitiveRoot a d)
    (hy : y ∈ Algebra.adjoin ℤ ({a} : Set ↥(algebraicClosure ℚ ℂ)))
    (sq : y^2 = (t : ↥(algebraicClosure ℚ ℂ)) - (a + a⁻¹)) :
    (Odd d → d = 1) ∧ ¬ 4 ∣ d := by
  constructor
  · intro od
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, t = 4*r+2 := ⟨t/4,by omega⟩
    obtain ⟨w,hw⟩ := oddStep hd ha od hy sq
    push_cast at hw
    let x : O := ⟨a, ha.isIntegral hd⟩
    let v : O := ⟨cosine a, (ha.isIntegral hd).add (ha.inv.isIntegral hd)⟩
    have zu : a*cosine a = a^2+1 := by
      unfold cosine
      rw [mul_add, mul_inv_cancel₀ (ha.ne_zero hd.ne'), pow_two]
    have e : cosine a ^ 2 = 2*((2*r+1)*cosine a - 4*(r : L)^2-3*r-(w : L)) := by
      linear_combination -hw/2
    have dv := orderLift hd ha 4 (x^2*((2*r+1)*v-4*(r : O)^2-3*r-w)-x^2-1) (by
      have co : ((2 : O) : L) = 2 := map_ofNat (integralClosure ℤ L).val 2
      have ct : ((3 : O) : L) = 3 := map_ofNat (integralClosure ℤ L).val 3
      have cf : ((4 : O) : L) = 4 := map_ofNat (integralClosure ℤ L).val 4
      push_cast [co,ct,cf]
      change a^4-1 = 2*(a^2*((2*r+1)*cosine a-4*(r : L)^2-3*r-(w : L))-a^2-1)
      linear_combination a^2*e - (a*cosine a+a^2+1)*zu)
    exact ((Nat.coprime_two_right.mpr od).pow_right 3).eq_one_of_dvd dv
  · rintro ⟨k, rfl⟩
    rw [show 4*k = (2*k)*2 by omega] at ha
    exact excludeFourth ht (ha.ne_zero (by omega)) hy sq
      (fourth a t y hy sq (2*k) (by omega) ha (even_two_mul k))

/-- The nontrivial orders in the remaining residue class are twice an odd number. -/
theorem _root_.gap5_mod4_eq1_order_even_twice_odd (r d : ℕ) (hd : 0 < d)
    (a y : ↥(algebraicClosure ℚ ℂ)) (ha : IsPrimitiveRoot a d)
    (hy : y ∈ Algebra.adjoin ℤ ({a} : Set ↥(algebraicClosure ℚ ℂ)))
    (sq : y^2 = (↑(4*r+2) : ↥(algebraicClosure ℚ ℂ)) - (a + a⁻¹)) :
    d = 1 ∨ ∃ n : ℕ, Odd n ∧ d = 2*n := by
  obtain ⟨odd, four⟩ := gap5_regular_mod4_eq1_odd_order_one (4*r+2) d (by omega) hd a y ha hy sq
  rcases Nat.even_or_odd d with ev | od
  · obtain ⟨n,rfl⟩ := even_iff_two_dvd.mp ev
    exact Or.inr ⟨n, Nat.odd_iff.mpr (by omega), rfl⟩
  exact Or.inl (odd od)

private lemma integerCosine (ht : 6 ≤ t) (hmod : t % 4 ≠ 2) (hq : 0 < q)
    (hz : IsPrimitiveRoot z q) (hy : y ∈ ℚ⟮cosine z⟯) (sq : y^2 = (t : L) - cosine z) :
    ∃ j : ℤ, -2 ≤ j ∧ j ≤ 2 ∧ cosine z = j := by
  have iy : IsIntegral ℤ y := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [sq]; exact (isIntegral_natCast _).sub ((hz.isIntegral hq).add (hz.inv.isIntegral hq)))
  have gen := integralGen hq z hz y hy iy
  have six : cosine z = 0 ∨ z^6 = 1 := by
    by_cases rem : t % 4 = 3
    · exact smallOrderThree hq hz gen sq rem
    rcases smallOrder hq z hz y gen t sq (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hz.dvd_of_pow_eq_one _ h) with rfl | rfl
    · exact Or.inr ((hz.pow_eq_one_iff_dvd 6).mpr (one_dvd _))
    exact (fifth hz y hy t (by omega) sq).elim
  rcases six with zero | a
  · exact ⟨0, by decide, by decide, by simpa using zero⟩
  have nz := hz.ne_zero hq.ne'
  have zu : z*cosine z = z^2+1 := by unfold cosine; rw [mul_add,mul_inv_cancel₀ nz,pow_two]
  have h : (cosine z-2)*(cosine z+2)*(cosine z-1)*(cosine z+1) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 nz)
    linear_combination (z^2-1)*a +
      (z*cosine z+z^2+1)*((z*cosine z)^2+(z^2+1)^2-5*z^2)*zu
  simp only [mul_eq_zero] at h
  rcases h with ((h | h) | h) | h
  · exact ⟨2, by decide, by decide, by push_cast; linear_combination h⟩
  · exact ⟨-2, by decide, by decide, by push_cast; linear_combination h⟩
  · exact ⟨1, by decide, by decide, by push_cast; linear_combination h⟩
  exact ⟨-1, by decide, by decide, by push_cast; linear_combination h⟩

private def Near (t s : ℕ) : Prop := t ≤ s^2+2 ∧ s^2 ≤ t+2

private lemma uniqueSquare {s r : ℕ} (ht : 6 ≤ t) (hs : Near t s) (hr : Near t r) : s = r := by
  have sep (a b : ℕ) (l : t ≤ a^2+2) (u : b^2 ≤ t+2) (ab : a < b) : False := by
    have h : 2 ≤ a := by nlinarith
    nlinarith [Nat.pow_le_pow_left (show a+1 ≤ b by omega) 2]
  exact le_antisymm (le_of_not_gt (sep r s hr.1 hs.2)) (le_of_not_gt (sep s r hs.1 hr.2))

private lemma squareInField (ht : 6 ≤ t) (hmod : t % 4 ≠ 2) (hq : 0 < q)
    (hz : IsPrimitiveRoot z q) (hy : y ∈ ℚ⟮cosine z⟯) (sq : y^2 = (t : L) - cosine z) :
    ∃ s : ℕ, Near t s ∧ y^2 = (s : L)^2 := by
  obtain ⟨j,lj,uj,ej⟩ := integerCosine ht hmod hq hz hy sq
  obtain ⟨p,r,ey⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ y).mp hy
  have fix (σ : L ≃ₐ[ℚ] L) : σ y = y := by
    simp only [ey,ej,map_div₀,← Polynomial.aeval_algHom_apply,map_intCast]
  obtain ⟨b,hb⟩ := fixedSquare y ((t : ℤ)-j) fix (by rw [sq,ej]; push_cast; rfl)
  have f : (t : ℤ)-j = (↑(b.natAbs^2) : ℤ) := by
    rw [Nat.cast_pow, Int.natAbs_sq, pow_two, hb]
  refine ⟨b.natAbs, ⟨by omega, by omega⟩, ?_⟩
  rw [sq,ej]
  simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_pow,Nat.cast_pow] using
    congrArg (fun m : ℤ => (m : L)) f

-- Passing to the real subfield separates the multiplicity argument from the order argument.
private lemma classify (ht : 6 ≤ t) (hmod : t % 4 ≠ 2) (hq : 0 < q)
    {w : ℂ} (hw : IsPrimitiveRoot w q) (x : ℝ)
    (link : (x : ℂ)^2 = 4*((t : ℂ)-(w+w⁻¹))) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ ∃ s : ℕ, Near t s ∧ x^2 = 4*(s : ℝ)^2 := by
  let a : L := ⟨w,mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic
    ((hw.isIntegral hq).tower_top (A := ℚ)))⟩
  let incl := (algebraicClosure ℚ ℂ).val.toRingHom
  have ha : incl a = w := rfl
  have root : IsPrimitiveRoot a q :=
    IsPrimitiveRoot.of_map_of_injective (f := incl) (by rwa [ha]) incl.injective
  let D := ℚ⟮cosine a⟯
  let F := (D.toSubfield.map incl).comap Complex.ofRealHom
  have sq : x^2 ∈ F := by
    refine Subfield.mem_comap.mpr (Subfield.mem_map.mpr ⟨4*((t : L)-cosine a),?_,?_⟩)
    · exact D.mul_mem (by norm_num) (D.sub_mem (D.natCast_mem t)
        (IntermediateField.mem_adjoin_simple_self ℚ _))
    change incl _ = ((x^2 : ℝ) : ℂ)
    simp only [cosine,map_mul,map_sub,map_ofNat,map_natCast,map_add,map_inv₀,ha,Complex.ofReal_pow]
    exact link.symm
  by_cases hx : x ∈ F
  · obtain ⟨b,hb,eb⟩ := Subfield.mem_map.mp (Subfield.mem_comap.mp hx)
    have e : (b/2)^2 = (t : L) - cosine a := by
      apply incl.injective
      rw [map_pow,map_div₀,map_ofNat,eb,map_sub,map_natCast,cosine,map_add,map_inv₀,ha]
      change ((x : ℂ)/2)^2 = _
      linear_combination link/4
    obtain ⟨s,hs,es⟩ := squareInField ht hmod hq root (D.div_mem hb (by norm_num)) e
    have ec := congrArg incl (show b^2 = 4*(s : L)^2 by linear_combination 4*es)
    rw [map_pow, eb, map_mul, map_ofNat, map_pow, map_natCast] at ec
    change (x : ℂ)^2 = _ at ec
    exact Or.inr ⟨s, hs, by exact_mod_cast ec⟩
  exact Or.inl ⟨F, sq, hx⟩

end Orders

section Spectrum
variable {ι : Type} [Fintype ι]

private def Paired (l : ι → ℝ) (x : ℝ) : Prop :=
  #{i | x = l i} = #{i | -x = l i}

-- Group the two sums on a common set of values closed under negation.
private lemma cancel (l : ι → ℝ) (g : ℝ → ℝ) (odd : ∀ x, g (-x) = -g x)
    (pair : ∀ i, Paired l (l i) ∨ g (l i) = 0) : ∑ i, g (l i) = 0 := by
  let T := univ.image l ∪ univ.image (fun i => -l i)
  have grouped (u : ι → ℝ) (hu : ∀ i ∈ univ, u i ∈ T) :
      ∑ i, g (u i) = ∑ y ∈ T, (#{i | y = u i} : ℝ) * g y := by
    rw [← sum_fiberwise_of_maps_to hu]
    refine sum_congr rfl fun y _ => ?_
    have e : ∑ i with u i = y, g (u i) = ∑ i with u i = y, g y :=
      sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2
    rw [e, sum_const, nsmul_eq_mul]
    simp only [eq_comm]
  have same : ∑ i, g (l i) = ∑ i, g (-l i) := by
    rw [grouped l (fun _ hi => mem_union_left _ (mem_image_of_mem _ hi)),
      grouped (fun i => -l i) (fun _ hi => mem_union_right _ (mem_image_of_mem _ hi))]
    refine sum_congr rfl fun y hy => ?_
    simp only [← neg_eq_iff_eq_neg]
    rcases mem_union.mp hy with a | a
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      rcases pair i with e | e
      · unfold Paired at e
        rw [e]
      rw [e,mul_zero,mul_zero]
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    rw [neg_neg]
    rcases pair i with e | e
    · unfold Paired at e
      rw [e]
    rw [odd,e,neg_zero,mul_zero,mul_zero]
  simp only [odd, sum_neg_distrib] at same
  linarith

variable [DecidableEq ι] {t : ℕ}

open Matrix in
private lemma mode (ht : 6 ≤ t) (hmod : t % 4 ≠ 2) (A C : Matrix ι ι ℤ)
    (h : (OddGapReg.liftM A).IsHermitian) (ks : ∀ i j, C i j = C j i) (nn : ∀ i j, 0 ≤ C i j)
    (row : ∀ i, ∑ j, C i j = 2) (bound : Fintype.card ι ≤ 4*t-8) (j : ι)
    (kv : OddGapReg.liftM C *ᵥ (h.eigenvectorBasis j).ofLp =
      ((t : ℝ) - h.eigenvalues j ^ 2/4) • (h.eigenvectorBasis j).ofLp) :
    Paired h.eigenvalues (h.eigenvalues j) ∨
      ∃ s : ℕ, Near t s ∧ h.eigenvalues j ^ 2 = 4*(s : ℝ)^2 := by
  let x := h.eigenvalues j
  let v : ι → ℝ := (h.eigenvectorBasis j).ofLp
  obtain ⟨z,w,u,e⟩ := reciprocal ((t : ℂ)-(x : ℂ)^2/4)
  have nz : z ≠ 0 := left_ne_zero_of_mul_eq_one e
  have a : z+z⁻¹ = (t : ℂ)-(x : ℂ)^2/4 := by
    rwa [show w = z⁻¹ from eq_inv_of_mul_eq_one_right e] at u
  have nonzero : ∃ i, (v i : ℂ) ≠ 0 := by
    by_contra! bad
    exact eigen_ne h j (funext fun i => Complex.ofReal_eq_zero.mp (bad i))
  have vc (i) : ∑ r, (C i r : ℂ)*(v r : ℂ) = (z+z⁻¹)*(v i : ℂ) := by
    rw [a]
    have k : ∑ r, (C i r : ℝ)*v r = ((t : ℝ)-x^2/4)*v i := congrFun kv i
    exact_mod_cast k
  obtain ⟨q,hq,_,hz⟩ := orderBound (t := t) C ks nn row bound (fun i => v i) nonzero z nz vc
  rcases classify ht hmod hq hz x (by rw [a]; ring) with ⟨F,u,v⟩ | exc
  · exact Or.inl (pairedCount A h F x u v)
  exact Or.inr exc

open Matrix in
private lemma mixedTrace (ht : 6 ≤ t) (hmod : t % 4 ≠ 2) (A C : Matrix ι ι ℤ)
    (sym : ∀ i j, A i j = A j i) (ks : ∀ i j, C i j = C j i) (nn : ∀ i j, 0 ≤ C i j)
    (row : ∀ i, ∑ j, C i j = 2) (bound : Fintype.card ι ≤ 4*t-8)
    (sq : A*A = (4*(t : ℤ)) • (1 : Matrix ι ι ℤ) - (4 : ℤ) • C) (nz : A.trace ≠ 0) :
    ∃ s : ℕ, (A*C).trace = ((t : ℤ)-(s : ℤ)^2) * A.trace := by
  let h := lift_symm A sym
  let l := h.eigenvalues
  have tr : (A.trace : ℝ) = ∑ i, l i :=
    (lift_trace A).symm.trans (trace_basis h _ l h.mulVec_eigenvectorBasis)
  have realSq := lift_square sq
  have scale : OddGapReg.liftM ((4 : ℤ) • C) = (4 : ℝ) • OddGapReg.liftM C := by
    ext i j
    simp only [OddGapReg.liftM, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  rw [scale, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at realSq
  have kv (i) : OddGapReg.liftM C *ᵥ (h.eigenvectorBasis i).ofLp =
      ((t : ℝ)-l i^2/4) • (h.eigenvectorBasis i).ofLp := by
    have e := residual_eigen h realSq i
    rw [smul_mulVec, show 4*(t : ℝ)-h.eigenvalues i^2 = 4*((t : ℝ)-l i^2/4) by
      unfold l; ring, mul_smul] at e
    exact smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) e
  have rule (i) := mode ht hmod A C h ks nn row bound i (kv i)
  -- A nonzero trace forces at least one unpaired mode.
  obtain ⟨s,hs⟩ : ∃ s, Near t s := by
    by_contra none
    have z := cancel l id (fun _ => rfl) (fun i => (rule i).imp_right
      fun ⟨s,hs,_⟩ => (none ⟨s,hs⟩).elim)
    exact nz (Int.cast_eq_zero.mp (tr.trans z))
  have mix := trace_basis h (OddGapReg.liftM A * OddGapReg.liftM C) (fun i => ((t : ℝ)-l i^2/4)*l i) (by
    intro i
    rw [← mulVec_mulVec, kv, mulVec_smul, h.mulVec_eigenvectorBasis, smul_smul])
  rw [← lift_mul, lift_trace] at mix
  let g (x : ℝ) := ((t : ℝ)-x^2/4)*x - ((t : ℝ)-(s : ℝ)^2)*x
  have z : ∑ i, g (l i) = 0 := by
    apply cancel l g (fun x => by unfold g; ring)
    intro i
    rcases rule i with p | ⟨r,hr,e⟩
    · exact Or.inl p
    right
    rw [uniqueSquare ht hr hs] at e
    unfold g l
    rw [e]
    ring
  refine ⟨s, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [mix, tr, mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  exact z

end Spectrum
end
end GapFive

/-- Regular gap-five exclusion at the critical order for the residues zero, two and three. -/
theorem gap5_regular_mod4_complete (m : ℕ) (hm : 1 ≤ m) (hmod : m % 4 ≠ 1)
    (G : BookGraph (4*m + 11) m (m + 5)) (reg : ∀ i j, G.deg i = G.deg j) : False := by
  by_cases sq : IsSquare (m+5)
  · exact G.gap5_regular_uniform sq reg
  let t := m+5
  have ht : 6 ≤ t := by unfold t; omega
  have rem : t % 4 ≠ 2 := by unfold t; omega
  have hp (i) : G.deg i = 2*(m : ℤ) + (↑(5 : ℕ) : ℤ) - 1 := by
    rw [gap5_regular_degree_unique m hm G reg i]
    norm_num
    ring
  have row (i) : ∑ j, K 5 G i j = 2 := by
    rw [K_row 5 m G hp]
    norm_num
  have bs : B 5 G * B 5 G = (4*(t : ℤ)) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • K 5 G := by
    rw [OddGapReg.square 5 m G hp]
    have e : (↑(4*m+2*5+1) : ℤ) + (↑(5 : ℕ)-2 : ℤ)^2 = 4*(t : ℤ) := by
      unfold t
      push_cast
      ring
    rw [e]
  have tr : (B 5 G).trace = 12*(t : ℤ)-28 := by
    rw [B_trace]
    unfold t
    push_cast
    ring
  have pos : 0 < (B 5 G).trace := by omega
  obtain ⟨s,mix⟩ := GapFive.mixedTrace ht rem (B 5 G) (K 5 G) (B_symm 5 G)
    (K_symm 5 G) (K_nonneg 5 G (by decide)) row
    (by rw [Fintype.card_option, Fintype.card_fin]; unfold t; omega) bs pos.ne'
  have nz : (t : ℤ)-(s : ℤ)^2 ≠ 0 := by
    intro e
    apply sq
    refine ⟨s, ?_⟩
    rw [← pow_two]
    exact_mod_cast sub_eq_zero.mp e
  have lower : (B 5 G).trace ≤ |(B 5 G * K 5 G).trace| := by
    rw [mix, abs_mul, abs_of_pos pos]
    exact le_mul_of_one_le_left pos.le (Int.one_le_abs nz)
  have upper : |(B 5 G * K 5 G).trace| ≤ 8*(t : ℤ)-16 := by
    have bound := BK_trace 5 m G hp
    norm_num at bound
    rw [abs_le] at bound ⊢
    unfold t
    omega
  omega

theorem gap5_regular_m12_impossible (G : BookGraph 59 12 17)
    (reg : ∀ i j, G.deg i = G.deg j) : False :=
  gap5_regular_mod4_complete 12 (by decide) (by decide) G reg

theorem gap5_regular_m19_impossible (G : BookGraph 87 19 24)
    (reg : ∀ i j, G.deg i = G.deg j) : False :=
  gap5_regular_mod4_complete 19 (by decide) (by decide) G reg

theorem gap5_regular_m94_impossible (G : BookGraph 387 94 99)
    (reg : ∀ i j, G.deg i = G.deg j) : False :=
  gap5_regular_mod4_complete 94 (by decide) (by decide) G reg

theorem gap5_regular_m162_impossible (G : BookGraph 659 162 167)
    (reg : ∀ i j, G.deg i = G.deg j) : False :=
  gap5_regular_mod4_complete 162 (by decide) (by decide) G reg
