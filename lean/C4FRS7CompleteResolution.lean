import InfiniteC4Books
import C4OddBooks
import C4RegularParity
import C4OddFRS7Infinite
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Rat.Lemmas

/-!
# C₄ versus books at order q² + q + 3

For odd q, each nonprincipal eigenvalue of the red adjacency matrix either
pairs with its negative or has integral absolute value. The latter values
lie in a single square interval. The trace and the parity of the order
then force a divisibility condition on q + 1.
-/

open Finset Polynomial IntermediateField

namespace FRS7Complete
noncomputable section

private abbrev L := ↥(algebraicClosure ℚ ℂ)
local instance : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ

private def cosine (z : L) := z + z⁻¹
private abbrev Integers := ↥(integralClosure ℤ L)
local notation "O" => Integers

private lemma twoNotUnit (x : O) (h : 2*x = 1) : False := by
  have a : (2 : L)*(x : L) = 1 := by
    have f := congrArg (integralClosure ℤ L).val h
    rw [map_mul,map_one,map_ofNat] at f
    exact f
  have e : algebraMap ℚ L (1/2) = (x : L) := by
    rw [map_div₀,map_one,map_ofNat]
    linear_combination -a/2
  have hi : IsIntegral ℤ (algebraMap ℚ L (1/2)) := e.symm ▸ (show IsIntegral ℤ (x : L) from x.2)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot ((algebraMap ℚ L).injective) hi)
  have f : (2 : ℚ)*(z : ℚ) = 1 := by change (2 : ℚ)*algebraMap ℤ ℚ z = 1; rw [hz]; norm_num
  have : 2*z = 1 := by exact_mod_cast f
  omega

-- A root of unity congruent to one modulo two has order at most two.
private lemma torsion (x w : O) (e : x = 1+2*w) (n : ℕ) (hn : 0 < n) (p : x^n = 1) :
    x^2 = 1 := by
  rcases Nat.even_or_odd n with ⟨r,hr⟩|⟨r,hr⟩
  · have u : (x^2)^r = 1 := by rw [← pow_mul,two_mul,← hr,p]
    have b := torsion (x^2) (2*(w+w^2)) (by rw [e]; ring) r (by omega) u
    rcases sq_eq_one_iff.mp b with a|a
    · exact a
    apply (twoNotUnit (-(w+w^2)) _).elim
    apply mul_left_cancel₀ (show (2 : O) ≠ 0 by norm_num)
    rw [e] at a
    linear_combination -a
  have aux (k : ℕ) : ∃ v : O, x^k = 1+2*w*((k : O)+2*v) := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      exact ⟨v+w*(k+2*v),by rw [pow_succ,hv,e]; push_cast; ring⟩
  obtain ⟨v,hv⟩ := aux n
  have d : 2*w*((n : O)+2*v) = 0 := by rw [p] at hv; linear_combination -hv
  rcases mul_eq_zero.mp d with a|a
  · rw [e,a]; norm_num
  rw [hr] at a
  push_cast at a
  exact (twoNotUnit (-r-v) (by linear_combination -a)).elim
termination_by n
decreasing_by omega

private lemma integralGen {q : ℕ} (hq : 0 < q) (z : L) (hz : IsPrimitiveRoot z q)
    (y : L) (hy : y ∈ ℚ⟮cosine z⟯) (iy : IsIntegral ℤ y) :
    y ∈ Algebra.adjoin ℤ ({z} : Set L) := by
  let K := ℚ⟮z⟯
  let a := IntermediateField.AdjoinSimple.gen ℚ z
  have inc : ℚ⟮cosine z⟯ ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr (K.add_mem a.2 (K.inv_mem a.2))
  let b : K := ⟨y,inc hy⟩
  have ib : IsIntegral ℤ b := IsIntegral.tower_bot ((algebraMap K L).injective) iy
  have : NeZero q := ⟨hq.ne'⟩
  have : IsCyclotomicExtension {q} ℚ K := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have ha : IsPrimitiveRoot a q := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  obtain ⟨v,hv⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton ha).isIntegral_iff.mp ib
  have f : b ∈ Algebra.adjoin ℤ ({a} : Set K) := hv ▸ v.2
  have g : (algebraMap K L b) ∈ (Algebra.adjoin ℤ ({a} : Set K)).map
      (IsScalarTower.toAlgHom ℤ K L) := ⟨b,f,rfl⟩
  rw [AlgHom.map_adjoin_singleton] at g
  exact g

private lemma lifted {z y : L} (hy : y ∈ Algebra.adjoin ℤ ({z} : Set L))
    (iz : IsIntegral ℤ z) (σ : L ≃ₐ[ℚ] L) (d : ℕ) (hd : d = 1 ∨ d = 2)
    (h : ∃ w : O, σ z = z^d + 2*(w : L)) :
    ∃ w : O, σ y = y^d + 2*(w : L) := by
  have int : Algebra.adjoin ℤ ({z} : Set L) ≤ integralClosure ℤ L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr iz)
  have co : ((2 : O) : L) = 2 := by exact map_ofNat (integralClosure ℤ L).val 2
  induction hy using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact h
  | algebraMap r =>
    simp only [algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
    rcases hd with rfl|rfl
    · exact ⟨0,by simp⟩
    rcases Int.even_or_odd r with ⟨s,rfl⟩|⟨s,rfl⟩
    · exact ⟨s-2*(s : O)^2,by push_cast [co]; ring⟩
    exact ⟨-s-2*(s : O)^2,by push_cast [co]; ring⟩
  | add x y hx hy a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    rw [map_add,hu,hv]
    rcases hd with rfl|rfl
    · exact ⟨u+v,by push_cast [co]; ring⟩
    exact ⟨u+v-⟨x,int hx⟩*⟨y,int hy⟩,by push_cast [co]; ring⟩
  | mul x y hx hy a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    rw [map_mul,hu,hv]
    exact ⟨u*(⟨y,int hy⟩ : O)^d+v*(⟨x,int hx⟩ : O)^d+2*u*v,by push_cast [co]; rw [mul_pow]; ring⟩

private lemma liftedSquare {q : ℕ} (hq : 0 < q) (z : L) (hz : IsPrimitiveRoot z q)
    (y : L) (hy : y ∈ Algebra.adjoin ℤ ({z} : Set L)) (t : ℕ)
    (sq : y^2 = (t : L) - cosine z)
    (d : ℕ) (hd : d = 1 ∨ d = 2) (a : L) (ha : IsPrimitiveRoot a q)
    (step : a = z^d ∨ a = -z^d) :
    ∃ w : O, (t : L) - cosine a = ((t : L) - cosine z)^d + 4*(w : L) := by
  have conj : IsConjRoot ℚ a z :=
    (cyclotomic_eq_minpoly_rat ha hq).symm.trans (cyclotomic_eq_minpoly_rat hz hq)
  obtain ⟨σ,rfl⟩ := conj.exists_algEquiv
  have iz := hz.isIntegral hq
  obtain ⟨v,hv⟩ := lifted hy iz σ d hd (by
    rcases step with e|e
    · exact ⟨0,by simp [e]⟩
    exact ⟨⟨-z^d,(iz.pow d).neg⟩,by rw [e]; change -z^d = z^d+2*(-z^d); ring⟩)
  have iy : IsIntegral ℤ y := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [sq]; exact (isIntegral_natCast _).sub (iz.add (hz.inv.isIntegral hq)))
  have he : σ y ^ 2 = (t : L) - cosine (σ z) := by
    simpa only [map_pow,cosine,map_sub,map_add,map_natCast,map_inv₀] using congrArg σ sq
  refine ⟨(⟨y,iy⟩ : O)^d*v+v^2,?_⟩
  rw [← he,hv,← sq,← pow_mul,mul_comm 2 d,pow_mul]
  push_cast
  ring

private lemma fourth (z : L) (t : ℕ) (y : L)
    (hy : y ∈ Algebra.adjoin ℤ ({z} : Set L)) (sq : y^2 = (t : L)-cosine z)
    (n : ℕ) (hn : 0 < n) (hz : IsPrimitiveRoot z (n*2)) (en : Even n) :
    cosine z = 0 := by
  have hq : 0 < n*2 := by omega
  have pn : z^n = -1 := (hz.pow hq rfl).eq_neg_one_of_two_right
  have a : IsPrimitiveRoot (-z) (n*2) := by
    have cp : (1+n).Coprime (n*2) := Nat.Coprime.mul_right
      (Nat.coprime_add_self_left.mpr (by simp)) (Nat.coprime_two_right.mpr (by
        obtain ⟨r,hr⟩ := en; exact ⟨r,by omega⟩))
    simpa [pow_add,pn] using hz.pow_of_coprime _ cp
  obtain ⟨w,hw⟩ := liftedSquare hq z hz y hy t sq 1 (by decide) (-z) a (by simp)
  have uw : cosine z = 2*(w : L) := by
    simp only [cosine,inv_neg,pow_one] at hw
    unfold cosine; linear_combination hw/2
  let x : O := ⟨z,hz.isIntegral hq⟩
  have ex : x^(n*2) = 1 := by apply Subtype.ext; push_cast; exact hz.pow_eq_one
  have e : -x^2 = 1+2*(-x*w) := by
    apply Subtype.ext
    have co : ((2 : O) : L) = 2 := map_ofNat (integralClosure ℤ L).val 2
    push_cast [co]
    change -z^2 = 1+2*(-z*(w : L))
    unfold cosine at uw
    linear_combination -z*uw + mul_inv_cancel₀ (hz.ne_zero hq.ne')
  have u := torsion _ _ e (n*2) hq (by rw [Even.neg_pow (by exact ⟨n,by omega⟩),← pow_mul,
    mul_comm 2, pow_mul,ex,one_pow])
  have q : z^4 = 1 := by
    rw [neg_sq,← pow_mul] at u
    have f := congrArg (fun r : O => (r : L)) u
    simp only [Subalgebra.coe_pow,Subalgebra.coe_one] at f
    exact f
  have cap := Nat.le_of_dvd (by decide : 0 < 4) (hz.dvd_of_pow_eq_one _ q)
  have n2 : n = 2 := by obtain ⟨r,hr⟩ := en; omega
  rw [n2] at pn
  have inv : z⁻¹ = -z := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg,← pow_two,pn,neg_neg]
  simp [cosine,inv]

private lemma smallOrder {q : ℕ} (hq : 0 < q) (z : L) (hz : IsPrimitiveRoot z q)
    (y : L) (hy : y ∈ Algebra.adjoin ℤ ({z} : Set L)) (t : ℕ)
    (sq : y^2 = (t : L) - cosine z) (ht : Odd t) :
    cosine z = 0 ∨ z^6 = 1 ∨ z^5 = 1 := by
  let u := cosine z
  let x : O := ⟨z,hz.isIntegral hq⟩
  let v : O := ⟨u,(hz.isIntegral hq).add (hz.inv.isIntegral hq)⟩
  have co : ((2 : O) : L) = 2 := map_ofNat (integralClosure ℤ L).val 2
  have cf : ((4 : O) : L) = 4 := map_ofNat (integralClosure ℤ L).val 4
  have lift (d : ℕ) (w : O) (e : z^d - 1 = 2*(w : L)) : q ∣ d*2 := by
    have a : x^d = 1+2*w := by
      apply Subtype.ext
      push_cast [co]
      change z^d = _
      linear_combination e
    have b : (x^d)^q = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,show x^q = 1 by apply Subtype.ext; push_cast; exact hz.pow_eq_one,one_pow]
    have c := torsion _ _ a q hq b
    rw [← pow_mul] at c
    exact hz.dvd_of_pow_eq_one _ (by
      have f := congrArg (fun r : O => (r : L)) c
      simp only [Subalgebra.coe_pow,Subalgebra.coe_one] at f
      exact f)
  have reduce (d : ℕ) (h : q ∣ d) : z^d = 1 := by
    obtain ⟨j,rfl⟩ := h
    rw [pow_mul,hz.pow_eq_one,one_pow]
  have zu : z*u = z^2+1 := by
    unfold u cosine
    rw [mul_add,mul_inv_cancel₀ (hz.ne_zero hq.ne'),pow_two]
  obtain ⟨r,hr⟩ : ∃ r : ℕ, t = 4*r+3 ∨ t = 4*r+1 := by
    obtain ⟨k,hk⟩ := ht
    exact ⟨t/4,by omega⟩
  rcases Nat.even_or_odd q with ev|od
  · obtain ⟨n,rfl⟩ := even_iff_two_dvd.mp ev
    rw [mul_comm 2 n] at hz hq
    rcases Nat.even_or_odd n with ne|no
    · exact Or.inl (fourth z t y hy sq n (by omega) hz ne)
    have pn : z^n = -1 := (hz.pow hq rfl).eq_neg_one_of_two_right
    have cp : (2+n).Coprime (n*2) := Nat.Coprime.mul_right
      (Nat.coprime_add_self_left.mpr (Nat.coprime_two_left.mpr no))
      (Nat.coprime_two_right.mpr (by obtain ⟨j,hj⟩ := no; exact ⟨j+1,by omega⟩))
    have ha : IsPrimitiveRoot (-z^2) (n*2) := by simpa [pow_add,pn] using hz.pow_of_coprime _ cp
    obtain ⟨w,hw⟩ := liftedSquare hq z hz y hy t sq 2 (by decide) _ ha (Or.inr rfl)
    have c : cosine (-z^2) = 2-u^2 := by
      unfold u cosine; rw [inv_neg,← inv_pow]
      linear_combination 2*mul_inv_cancel₀ (hz.ne_zero hq.ne')
    rw [c] at hw
    change (t : L)-(2-u^2) = ((t : L)-u)^2+4*(w : L) at hw
    rcases hr with rfl|rfl <;> push_cast at hw
    · have a : u = 2*(4*(r : L)^2+5*r+(w : L)+2-(2*r+1)*u) := by
        linear_combination hw/2
      have dv := lift 2 (x*(4*(r : O)^2+5*r+w+2-(2*r+1)*v)-1) (by
        have cfive : ((5 : O) : L) = 5 := map_ofNat (integralClosure ℤ L).val 5
        push_cast [co,cf,cfive]
        change z^2-1 = 2*(z*(4*(r : L)^2+5*r+(w : L)+2-(2*r+1)*u)-1)
        linear_combination z*a - zu)
      have dn : n ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv
      have n1 := (Nat.coprime_two_right.mpr no).dvd_of_dvd_mul_right
        (show n ∣ 1*2 by simpa using dn)
      exact Or.inr (Or.inl (reduce 6 (by rw [Nat.eq_one_of_dvd_one n1]; decide)))
    have a : u+1 = 2*((w : L)+4*r^2+r+1-2*r*u) := by linear_combination hw/2
    have dv := lift 3 ((x-1)*x*(w+4*(r : O)^2+r+1-2*r*v)) (by
      push_cast [co,cf]
      change z^3-1 = 2*((z-1)*z*((w : L)+4*r^2+r+1-2*r*u))
      linear_combination (z-1)*z*a - (z-1)*zu)
    exact Or.inr (Or.inl (reduce _ dv))
  have cp := Nat.coprime_two_right.mpr od
  obtain ⟨w,hw⟩ := liftedSquare hq z hz y hy t sq 2 (by decide) _
    (hz.pow_of_coprime 2 cp.symm) (Or.inl rfl)
  have c : cosine (z^2) = u^2-2 := by
    unfold u cosine; rw [← inv_pow]
    linear_combination -2*mul_inv_cancel₀ (hz.ne_zero hq.ne')
  rw [c] at hw
  change (t : L)-(u^2-2) = ((t : L)-u)^2+4*(w : L) at hw
  rcases hr with rfl|rfl <;> push_cast at hw
  · have a : u^2+u = 2*((2*r+2)*u-4*(r : L)^2-5*r-1-(w : L)) := by
      linear_combination -hw/2
    have dv := lift 6 ((x^2+x+1)*x^2*((2*r+2)*v-4*(r : O)^2-5*r-1-w)
        -x^5-2*x^4-2*x^3-2*x^2-x-1) (by
      have cfive : ((5 : O) : L) = 5 := map_ofNat (integralClosure ℤ L).val 5
      push_cast [co,cf,cfive]
      change z^6-1 = 2*((z^2+z+1)*z^2*((2*r+2)*u-4*(r : L)^2-5*r-1-(w : L))
        -z^5-2*z^4-2*z^3-2*z^2-z-1)
      linear_combination (z^2+z+1)*z^2*a - (z^2+z+1)*(z*u+z^2+1+z)*zu)
    exact Or.inr (Or.inl (reduce _ (cp.dvd_of_dvd_mul_right dv)))
  have a : u^2+u-1 = 2*((2*r+1)*u-4*r^2-r-(w : L)) := by linear_combination -hw/2
  have dv := lift 5 ((x-1)*x^2*((2*r+1)*v-4*(r : O)^2-r-w)) (by
    push_cast [co,cf]
    change z^5-1 = 2*((z-1)*z^2*((2*r+1)*u-4*r^2-r-(w : L)))
    linear_combination (z-1)*z^2*a - (z-1)*(z*u+z^2+1+z)*zu)
  exact Or.inr (Or.inr (reduce _ (cp.dvd_of_dvd_mul_right dv)))

private lemma fixedSquare (x : L) (n : ℤ)
    (fix : ∀ σ : L ≃ₐ[ℚ] L, σ x = x) (eq : x^2 = (n : L)) : IsSquare n := by
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr fix)
  have f : (r : L) = x := hr
  have a : (n : ℚ) = r^2 := by
    apply Rat.cast_injective (α := L)
    push_cast
    rw [f,eq]
  exact Rat.isSquare_intCast_iff.mp ⟨r,by rw [a,pow_two]⟩

private lemma fifth {z : L} (hz : IsPrimitiveRoot z 5)
    (y : L) (hy : y ∈ ℚ⟮cosine z⟯) (t : ℕ) (ht : 2 ≤ t)
    (sq : y^2 = (t : L) - cosine z) : False := by
  let u := cosine z
  have nz := hz.ne_zero (by decide)
  have zu : z*u = z^2+1 := by unfold u cosine; rw [mul_add,mul_inv_cancel₀ nz,pow_two]
  have pol : u^2+u-1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr (hz.ne_one (by decide))) (pow_ne_zero 2 nz))
    linear_combination hz.pow_eq_one + (z-1)*(z*u+z^2+1+z)*zu
  have cp := hz.pow_of_coprime 2 (by decide)
  have conj : IsConjRoot ℚ (z^2) z :=
    (cyclotomic_eq_minpoly_rat cp (by decide)).symm.trans (cyclotomic_eq_minpoly_rat hz (by decide))
  obtain ⟨σ,e⟩ := conj.exists_algEquiv
  have su : σ u = -1-u := by
    unfold u cosine at *
    rw [map_add,map_inv₀,e,← inv_pow]
    linear_combination pol - 2*mul_inv_cancel₀ nz
  obtain ⟨p,r,ey⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ y).mp hy
  let f (a : L) := aeval a p / aeval a r
  change y = f u at ey
  have act (τ : L ≃ₐ[ℚ] L) (a : L) : τ (f a) = f (τ a) := by
    simp only [f,map_div₀,aeval_algHom_apply]
  have fix (τ : L ≃ₐ[ℚ] L) : τ (y*σ y) = y*σ y := by
    have d := congrArg τ pol
    simp only [map_sub,map_add,map_one,map_zero,map_pow] at d
    have cases : (τ u - u)*(τ u+1+u) = 0 := by linear_combination d-pol
    rw [ey,act,su,map_mul,act,act,map_sub,map_neg,map_one]
    rcases mul_eq_zero.mp cases with l|l
    · rw [sub_eq_zero.mp l]
    rw [show τ u = -1-u by linear_combination l,show (-1 : L)-(-1-u) = u by ring,mul_comm]
  have a := congrArg σ sq
  change y^2 = (t : L)-u at sq
  change σ (y^2) = σ ((t : L)-u) at a
  rw [map_pow,map_sub,map_natCast,su] at a
  obtain ⟨b,hb⟩ := fixedSquare _ ((t : ℤ)^2+t-1) fix (by
    rw [mul_pow,sq,a]; push_cast; linear_combination -pol)
  rcases le_or_gt b (t : ℤ) with b1|b1 <;> rcases le_or_gt b (-(t : ℤ)-1) with b2|b2 <;>
    nlinarith [show (2 : ℤ) ≤ t by omega]

private lemma oddCosine {q t : ℕ} (ht : 5 ≤ t) (odd : Odd t)
    (hq : 0 < q) (z : L) (hz : IsPrimitiveRoot z q)
    (y : L) (hy : y ∈ ℚ⟮cosine z⟯) (sq : y^2 = (t : L) - cosine z) :
    ∃ j : ℤ, cosine z = j := by
  have iy : IsIntegral ℤ y := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [sq]; exact (isIntegral_natCast _).sub ((hz.isIntegral hq).add (hz.inv.isIntegral hq)))
  rcases smallOrder hq z hz y (integralGen hq z hz y hy iy) t sq odd with zero|a|a
  · exact ⟨0,by simpa using zero⟩
  · have nz := hz.ne_zero hq.ne'
    have zu : z*cosine z = z^2+1 := by unfold cosine; rw [mul_add,mul_inv_cancel₀ nz,pow_two]
    have h : (cosine z-2)*(cosine z+2)*(cosine z-1)*(cosine z+1) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 nz)
      linear_combination (z^2-1)*a +
        (z*cosine z+z^2+1)*((z*cosine z)^2+(z^2+1)^2-5*z^2)*zu
    rcases mul_eq_zero.mp h with h|h
    · rcases mul_eq_zero.mp h with h|h
      · rcases mul_eq_zero.mp h with h|h
        · exact ⟨2,by push_cast; linear_combination h⟩
        exact ⟨-2,by push_cast; linear_combination h⟩
      exact ⟨1,by push_cast; linear_combination h⟩
    exact ⟨-1,by push_cast; linear_combination h⟩

  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hz.dvd_of_pow_eq_one _ a) with rfl|rfl
  · have h := hz.pow_eq_one
    rw [pow_one] at h
    exact ⟨2,by norm_num [cosine,h]⟩
  exact (fifth hz y hy t (by omega) sq).elim

-- In the rational cosine cases a square root in the cosine field is integral.
private lemma exceptional {t q : ℕ} (ht : 5 ≤ t) (odd : Odd t) (hq : 0 < q)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (x : ℝ)
    (link : (x : ℂ)^2 = (t : ℂ)-(z+z⁻¹)) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ ∃ s : ℕ, x^2 = (s : ℝ)^2 := by
  let a : L := ⟨z,mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic
    ((hz.isIntegral hq).tower_top (A := ℚ)))⟩
  let incl := (algebraicClosure ℚ ℂ).val.toRingHom
  have ha : incl a = z := rfl
  have root : IsPrimitiveRoot a q :=
    IsPrimitiveRoot.of_map_of_injective (f := incl) (by rwa [ha]) incl.injective
  let D := ℚ⟮cosine a⟯
  let F := (D.toSubfield.map incl).comap Complex.ofRealHom
  have sq : x^2 ∈ F := by
    refine Subfield.mem_comap.mpr (Subfield.mem_map.mpr ⟨(t : L)-cosine a,?_,?_⟩)
    · exact D.sub_mem (D.natCast_mem t)
        (IntermediateField.mem_adjoin_simple_self ℚ _)
    change incl _ = ((x^2 : ℝ) : ℂ)
    simp only [cosine,map_sub,map_natCast,map_add,map_inv₀,ha,Complex.ofReal_pow]
    exact link.symm
  by_cases hx : x ∈ F
  · obtain ⟨y,hy,ey⟩ := Subfield.mem_map.mp (Subfield.mem_comap.mp hx)
    have e : y^2 = (t : L) - cosine a := by
      apply incl.injective
      rw [map_pow,ey,map_sub,map_natCast,cosine,map_add,map_inv₀,ha]
      exact link
    obtain ⟨j,ej⟩ := oddCosine ht odd hq a root y hy e
    obtain ⟨p,r,ey'⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ y).mp hy
    have fix (σ : L ≃ₐ[ℚ] L) : σ y = y := by
      simp only [ey',ej,map_div₀,← aeval_algHom_apply,map_intCast]
    obtain ⟨b,hb⟩ := fixedSquare y ((t : ℤ)-j) fix (by rw [e,ej]; push_cast; rfl)
    have eb : y^2 = (b.natAbs : L)^2 := by
      have f : (t : ℤ)-j = (b.natAbs : ℤ)^2 := by rw [Int.natAbs_sq,pow_two,hb]
      rw [e,ej]
      simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_pow] using
        congrArg (fun m : ℤ => (m : L)) f
    have ec := congrArg incl eb
    rw [map_pow,ey,map_pow,map_natCast] at ec
    change (x : ℂ)^2 = _ at ec
    exact Or.inr ⟨b.natAbs,by exact_mod_cast ec⟩
  exact Or.inl ⟨F,sq,hx⟩

variable {ι : Type}

-- Multiplication by z preserves a finite set of directed edge amplitudes.
private lemma orderBound [Fintype ι] [DecidableEq ι] (K : ι → Finset ι)
    (ks : ∀ i j, j ∈ K i ↔ i ∈ K j)
    (row : ∀ i, (K i).card = 2) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (vec : ∀ i, ∑ j ∈ K i, v j = (z+z⁻¹)*v i) :
    ∃ d, 0 < d ∧ IsPrimitiveRoot z d := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ z^d = 1 by
    obtain ⟨d,hd,e⟩ := this
    exact ⟨orderOf z,Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one e) hd,
      IsPrimitiveRoot.orderOf z⟩
  by_cases z2 : z^2 = 1
  · exact ⟨2,by decide,z2⟩
  choose a b ne ab using fun i => card_eq_two.mp (row i)
  have edge (i j) : j ∈ K i ↔ a i = j ∨ b i = j := by simp [ab,eq_comm]
  have val (i) : v (a i)+v (b i) = (z+z⁻¹)*v i := by
    simpa [ab,ne] using vec i
  let f := fun i j => z*v i-v j
  let D := (univ.image fun i => f i (a i)) ∪ (univ.image fun i => f i (b i))
  have mem (i j) (e : j ∈ K i) : f i j ∈ D := by
    rcases (edge i j).mp e with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have step (i j r) (e : v j + v r = (z+z⁻¹)*v i) (hr : r ∈ K i) :
      z * f i j ∈ D := by
    have t : z*f i j = f r i := by
      unfold f
      linear_combination -z*e - v i*mul_inv_cancel₀ hz
    rw [t]
    exact mem r i ((ks i r).mp hr)
  have closed (x) (hx : x ∈ D) : z*x ∈ D := by
    rcases mem_union.mp hx with e|e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact step i (a i) (b i) (val i) ((edge _ _).mpr (Or.inr rfl))
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact step i (b i) (a i) ((add_comm _ _).trans (val i)) ((edge _ _).mpr (Or.inl rfl))
  obtain ⟨i,hi⟩ := nz
  have pos := (edge i (a i)).mpr (Or.inl rfl)
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ D, x ≠ 0 := by
    by_cases h : f i (a i) = 0
    · refine ⟨_,mem (a i) i ((ks i _).mp pos),?_⟩
      intro e
      unfold f at h e
      exact mul_ne_zero (sub_ne_zero.mpr z2) hi (by linear_combination z*h + e)
    exact ⟨_,mem i (a i) pos,h⟩
  have reach (n : ℕ) : z^n*x ∈ D := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc]; exact closed _ ih
  have card : D.card < (range (D.card+1)).card := by simp
  obtain ⟨j,_,r,_,nj,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ z^d = 1 := by
    exact ⟨u-l,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases nj.lt_or_gt with h|h
  · exact rep j r h e
  exact rep r j h e.symm

private lemma reciprocal (u : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ z+z⁻¹ = u := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (u^2-4) (by decide : 0 < 2)
  have e : (u+v)/2 * ((u-v)/2) = 1 := by linear_combination -hv/4
  refine ⟨_,left_ne_zero_of_mul_eq_one e,?_⟩
  rw [← eq_inv_of_mul_eq_one_right e]
  ring

-- The two evaluations of each integer polynomial are a ± bx over F.
private lemma conjugateRoot (F : Subfield ℝ) (x : ℝ) (h2 : x^2 ∈ F) (hx : x ∉ F)
    (p : ℤ[X]) :
    (p.map (Int.castRingHom ℝ)).IsRoot x ↔ (p.map (Int.castRingHom ℝ)).IsRoot (-x) := by
  have rep : ∃ a ∈ F, ∃ b ∈ F, (p.map (Int.castRingHom ℝ)).eval x = a+b*x ∧
      (p.map (Int.castRingHom ℝ)).eval (-x) = a-b*x := by
    induction p using Polynomial.induction_on with
    | C n => exact ⟨n,F.intCast_mem n,0,F.zero_mem,by simp⟩
    | add p r hp hr =>
      obtain ⟨a,ha,b,hb,e,f⟩ := hp
      obtain ⟨c,hc,d,hd,g,h⟩ := hr
      refine ⟨a+c,F.add_mem ha hc,b+d,F.add_mem hb hd,?_⟩
      simp only [Polynomial.map_add,eval_add,e,f,g,h]
      constructor <;> ring
    | monomial n a ih =>
      obtain ⟨b,hb,c,hc,e,f⟩ := ih
      refine ⟨c*x^2,F.mul_mem hc h2,b,hb,?_⟩
      rw [pow_succ,← mul_assoc]
      rw [Polynomial.map_mul,map_X,eval_mul,eval_mul,eval_X,eval_X,e,f]
      constructor <;> ring
  obtain ⟨a,ha,b,hb,e,f⟩ := rep
  rw [IsRoot.def,IsRoot.def,e,f]
  by_cases z : b = 0
  · simp [z]
  constructor
  · intro h
    exact (hx (by rw [show x = -a/b from (eq_div_iff z).mpr (by linarith)]
                  exact F.div_mem (F.neg_mem ha) hb)).elim
  · intro h
    exact (hx (by rw [show x = a/b from (eq_div_iff z).mpr (by linarith)]
                  exact F.div_mem ha hb)).elim

private lemma pairedCount [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) {B : Matrix ι ι ℝ}
    (h : B.IsHermitian) (cast : A.map (Int.castRingHom ℝ) = B)
    (F : Subfield ℝ) (x : ℝ) (h2 : x^2 ∈ F) (hx : x ∉ F) :
    #{i | x = h.eigenvalues i} = #{i | -x = h.eigenvalues i} := by
  have count (y : ℝ) : #{i | y = h.eigenvalues i} = B.charpoly.rootMultiplicity y := by
    rw [← count_roots,h.roots_charpoly_eq_eigenvalues,Multiset.count_map,
      RCLike.ofReal_real_eq_id,Function.id_comp]
    rfl
  rw [count,count]
  have same (n : ℕ) : n < B.charpoly.rootMultiplicity x ↔ n < B.charpoly.rootMultiplicity (-x) := by
    rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative B.charpoly_monic.ne_zero,
      lt_rootMultiplicity_iff_isRoot_iterate_derivative B.charpoly_monic.ne_zero]
    apply forall_congr'
    intro k
    rw [← cast,Matrix.charpoly_map,iterate_derivative_map,conjugateRoot F x h2 hx]
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _ ((same _).mp h)))
    (le_of_not_gt fun h => (lt_irrefl _ ((same _).mpr h)))

open Matrix OddFRS OddFRS.Graph

variable {N q : ℕ} (G : Graph N q)
local notation "V" => Fin N
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

private lemma symmetric : G.A.IsHermitian := by
  ext i j
  simp only [A,entry,Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
  rw [if_congr G.symm rfl rfl]

private lemma missedEigen {x : ℝ} {v : V → ℝ} (ev : G.A *ᵥ v = x • v)
    (jv : J *ᵥ v = 0) : G.E *ᵥ v = ((q : ℝ)-x^2) • v := by
  have e : (G.A * G.A) *ᵥ v = x^2 • v := by
    rw [← mulVec_mulVec,ev,mulVec_smul,ev,smul_smul,pow_two]
  rw [G.squareA,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,jv,add_zero] at e
  rw [sub_smul,← e,sub_sub_cancel]

private lemma support {x : ℝ} {v : V → ℝ} (nz : v ≠ 0)
    (ev : G.E *ᵥ v = ((q : ℝ)-x^2) • v) :
    (q : ℝ) ≤ x^2+2 ∧ x^2 ≤ (q : ℝ)+2 := by
  have vec : Module.End.HasEigenvector (Matrix.toLin' G.E) ((q : ℝ)-x^2) v :=
    ⟨Module.End.mem_eigenspace_iff.mpr ev,nz⟩
  obtain ⟨k,hk⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_of_hasEigenvector vec)
  have dn : k ∉ G.D k := fun h => (G.memD.mp h).1 rfl
  have off : ∀ j ∈ univ.erase k, ‖G.E k j‖ = if j ∈ G.D k then (1 : ℝ) else 0 := by
    intro j _
    simp [E,entry,apply_ite norm]
  have sub : G.D k ⊆ univ.erase k :=
    fun z hz => mem_erase.mpr ⟨(G.memD.mp hz).1,mem_univ _⟩
  rw [Metric.mem_closedBall,Real.dist_eq,sum_congr rfl off,sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr sub,G.two_missing] at hk
  norm_num [E,entry,dn,abs_le] at hk
  constructor <;> linarith

private lemma zeroSum {x : ℝ} {v : V → ℝ} (ev : G.A *ᵥ v = x • v)
    (ne : x ≠ (q : ℝ)+1) : J *ᵥ v = 0 := by
  have h : (x-((q : ℝ)+1)) • (J *ᵥ v) = 0 := by
    rw [sub_smul,← mulVec_smul,← ev,mulVec_mulVec,G.AJ.2,smul_mulVec,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)

-- At the principal eigenvalue the projection away from the constants vanishes.
private lemma constantMode {v : V → ℝ} (ev : G.A *ᵥ v = ((q : ℝ)+1) • v) :
    J *ᵥ v = (N : ℝ) • v := by
  let w := J *ᵥ v - (N : ℝ) • v
  by_contra h
  have nz : w ≠ 0 := sub_ne_zero.mpr h
  have ew : G.A *ᵥ w = ((q : ℝ)+1) • w := by
    unfold w
    rw [mulVec_sub,mulVec_mulVec,G.AJ.1,smul_mulVec,mulVec_smul,ev,smul_sub,smul_comm (N : ℝ)]
  have zw : J *ᵥ w = 0 := by
    unfold w
    rw [mulVec_sub,mulVec_mulVec,J_square,smul_mulVec,mulVec_smul,sub_self]
  have top := (support G nz (missedEigen G ew zw)).2
  have hq : (5 : ℝ) ≤ q := by exact_mod_cast G.hq
  nlinarith

-- Diagonalize J in the same basis as A and count its nonzero entries by trace.
private lemma principal (h : G.A.IsHermitian) :
    ∃ p, h.eigenvalues p = (q : ℝ)+1 ∧ ∀ i, i ≠ p → h.eigenvalues i ≠ (q : ℝ)+1 := by
  let U : Mat := h.eigenvectorUnitary
  let d (i : V) : ℝ := if h.eigenvalues i = (q : ℝ)+1 then N else 0
  have ju : J * U = U * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (J *ᵥ (h.eigenvectorBasis j).ofLp) i = (h.eigenvectorBasis j).ofLp i * d j
    have e := h.mulVec_eigenvectorBasis j
    by_cases c : h.eigenvalues j = (q : ℝ)+1
    · rw [c] at e
      rw [constantMode G e]
      simp [d,c,mul_comm]
    rw [zeroSum G e c]
    simp [d,c]
  have tr : (N : ℝ) = ∑ i, d i := by
    have u : star U * U = 1 := h.eigenvectorUnitary.property.1
    have v : U * star U = 1 := h.eigenvectorUnitary.property.2
    rw [← traceJ,← Matrix.trace_diagonal,← one_mul (diagonal d),← u,mul_assoc,← ju,
      Matrix.trace_mul_comm,mul_assoc,v,mul_one]
  let S := univ.filter fun i => h.eigenvalues i = (q : ℝ)+1
  have eq : (N : ℝ) = S.card * (N : ℝ) := by
    simpa only [d,← sum_filter,sum_const,nsmul_eq_mul] using tr
  have np : N ≠ 0 := by rw [G.order]; omega
  have one : S.card = 1 := by
    have a : (S.card : ℝ) = 1 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr np)
      (by rw [one_mul,← eq])
    exact_mod_cast a
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
  exact ⟨p,(mem_filter.mp (show p ∈ S by simp [hp])).2,fun i hi e =>
    hi (mem_singleton.mp (hp ▸ (show i ∈ S from mem_filter.mpr ⟨mem_univ _,e⟩)))⟩

private def Paired (S : Finset ι) (f : ι → ℝ) (x : ℝ) : Prop :=
  #{i ∈ S | x = f i} = #{i ∈ S | -x = f i}

private lemma mode (h : G.A.IsHermitian) (p : V) (hp : h.eigenvalues p = (q : ℝ)+1)
    (i : V) (hi : h.eigenvalues i ≠ (q : ℝ)+1) :
    (q : ℝ) ≤ h.eigenvalues i ^ 2 + 2 ∧ h.eigenvalues i ^ 2 ≤ (q : ℝ)+2 ∧
    (Paired (univ.erase p) h.eigenvalues (h.eigenvalues i) ∨
      ∃ s : ℕ, h.eigenvalues i ^ 2 = (s : ℝ)^2) := by
  let v : V → ℝ := (h.eigenvectorBasis i).ofLp
  let x := h.eigenvalues i
  have nz : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  have e : G.A *ᵥ v = x • v := h.mulVec_eigenvectorBasis i
  have ev := missedEigen G e (zeroSum G e hi)
  obtain ⟨lo,up⟩ := support G nz ev
  refine ⟨lo,up,?_⟩
  obtain ⟨z,hz,eq⟩ := reciprocal ((q : ℂ)-(x : ℂ)^2)
  have nonzero : ∃ j, (v j : ℂ) ≠ 0 := by
    by_contra! bad
    exact nz (funext fun j => Complex.ofReal_eq_zero.mp (bad j))
  have vc (j) : ∑ r ∈ G.D j, (v r : ℂ) = (z+z⁻¹)*(v j : ℂ) := by
    have kv : ∑ r ∈ G.D j, v r = ((q : ℝ)-x^2)*v j := by
      simpa only [E,entry,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,one_mul,
        zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,Pi.smul_apply,smul_eq_mul]
        using congrFun ev j
    rw [eq]
    exact_mod_cast kv
  obtain ⟨d,hd,root⟩ := orderBound G.D (fun _ _ => G.symD) G.two_missing
    (fun j => v j) nonzero z hz vc
  rcases exceptional G.hq G.odd hd root x (by rw [eq]; ring) with ⟨F,h2,hx⟩|sq
  · left
    let A₀ : Matrix V V ℤ := Matrix.of fun j k => if k ∈ G.red j then 1 else 0
    have cast : A₀.map (Int.castRingHom ℝ) = G.A := by
      ext j k
      simp [A₀,A,entry]
    have neg : -x ≠ (q : ℝ)+1 := by
      intro c
      have hq : (5 : ℝ) ≤ q := by exact_mod_cast G.hq
      have xx : x = -((q : ℝ)+1) := by linarith
      rw [xx] at up
      nlinarith
    unfold Paired
    rw [filter_erase,filter_erase,erase_eq_of_notMem (by simp [hp,hi]),
      erase_eq_of_notMem (by simp [hp,show -h.eigenvalues i ≠ (q : ℝ)+1 from neg])]
    exact pairedCount A₀ h cast F x h2 hx
  exact Or.inr sq

-- Summing by both f and -f keeps the multiplicities of repeated eigenvalues.
private lemma cancel (S : Finset ι) (f : ι → ℝ) (g : ℝ → ℝ)
    (opp : ∀ i ∈ S, g (-f i) = -g (f i))
    (pair : ∀ i ∈ S, Paired S f (f i) ∨ g (f i) = 0) :
    ∑ i ∈ S, g (f i) = 0 := by
  let T := S.image f ∪ S.image (fun i => -f i)
  have grouped (u : ι → ℝ) (hu : ∀ i ∈ S, u i ∈ T) :
      ∑ i ∈ S, g (u i) = ∑ y ∈ T, (#{i ∈ S | y = u i} : ℝ) * g y := by
    rw [← sum_fiberwise_of_maps_to hu]
    refine sum_congr rfl fun y _ => ?_
    have e : ∑ i ∈ S with u i = y, g (u i) = ∑ i ∈ S with u i = y, g y :=
      sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2
    rw [e,sum_const,nsmul_eq_mul]
    simp only [eq_comm]
  have same : ∑ i ∈ S, g (f i) = ∑ i ∈ S, g (-f i) := by
    rw [grouped f (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)),
      grouped (fun i => -f i) (fun i hi => mem_union_right _ (mem_image_of_mem _ hi))]
    refine sum_congr rfl fun y hy => ?_
    simp only [← neg_eq_iff_eq_neg]
    rcases mem_union.mp hy with a|a
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      rcases pair i hi with e|e
      · unfold Paired at e
        rw [e]
      rw [e,mul_zero,mul_zero]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    rw [neg_neg]
    rcases pair i hi with e|e
    · unfold Paired at e
      rw [e]
    rw [opp i hi,e,neg_zero,mul_zero,mul_zero]
  rw [sum_congr rfl opp,sum_neg_distrib] at same
  linarith

private lemma uniqueSquare {s t : ℕ} (hq : 5 ≤ q)
    (ls : q ≤ s^2+2) (us : s^2 ≤ q+2) (lt : q ≤ t^2+2) (ut : t^2 ≤ q+2) :
    s = t := by
  have sep (a b : ℕ) (l : q ≤ a^2+2) (u : b^2 ≤ q+2) (ab : a < b) : False := by
    have h : 2 ≤ a := by nlinarith
    nlinarith [Nat.pow_le_pow_left (show a+1 ≤ b by omega) 2]
  exact le_antisymm (le_of_not_gt (sep t s lt us)) (le_of_not_gt (sep s t ls ut))

-- Subtract s times the sign from each term. The remaining odd function
-- vanishes on the exceptional modes and cancels on every paired fiber.
private lemma traceDivisor (S : Finset ι) (f : ι → ℝ) (hq : 5 ≤ q)
    (even : Even S.card) (tr : (∑ i ∈ S, f i) + ((q : ℝ)+1) = 0)
    (modes : ∀ i ∈ S, (q : ℝ) ≤ f i ^ 2 + 2 ∧ f i ^ 2 ≤ (q : ℝ)+2 ∧
      (Paired S f (f i) ∨ ∃ s : ℕ, f i ^ 2 = (s : ℝ)^2)) :
    ∃ s : ℕ, q ≤ s^2+2 ∧ s^2 ≤ q+2 ∧ 2*s ∣ q+1 := by
  have ex : ∃ i ∈ S, ¬ Paired S f (f i) := by
    by_contra! h
    have z := cancel S f id (fun _ _ => rfl) (fun i hi => Or.inl (h i hi))
    simp only [id_eq] at z
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have band (i) (hi : i ∈ S) (t : ℕ) (e : f i ^ 2 = (t : ℝ)^2) :
      q ≤ t^2+2 ∧ t^2 ≤ q+2 := by
    obtain ⟨l,u,_⟩ := modes i hi
    rw [e] at l u
    exact_mod_cast And.intro l u
  obtain ⟨i,hi,unpaired⟩ := ex
  obtain ⟨s,hs⟩ := (modes i hi).2.2.resolve_left unpaired
  obtain ⟨l,u⟩ := band i hi s hs
  have sp : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by nlinarith)
  let g (x : ℝ) := x - (if 0 < x then (s : ℝ) else -(s : ℝ))
  have z : ∑ j ∈ S, g (f j) = 0 := by
    apply cancel S f
    · intro j hj
      have nz : f j ≠ 0 := by
        intro h
        have a := (modes j hj).1
        rw [h] at a
        linarith [show (5 : ℝ) ≤ q by exact_mod_cast hq]
      rcases nz.lt_or_gt with b|b <;> simp [g,b,not_lt.mpr b.le] <;> ring
    intro j hj
    rcases (modes j hj).2.2 with pair|⟨t,ht⟩
    · exact Or.inl pair
    right
    obtain ⟨a,b⟩ := band j hj t ht
    rw [← uniqueSquare hq l u a b] at ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with e|e <;> simp [g,e,sp,not_lt.mpr sp.le]
  let P := S.filter fun j => 0 < f j
  let M := S.filter fun j => ¬ 0 < f j
  have pm : P.card + M.card = S.card := card_filter_add_card_filter_not _
  obtain ⟨k,hk⟩ := even
  have eq : ((q : ℝ)+1) = (2*s : ℝ)*((k : ℝ)-P.card) := by
    have c : (P.card : ℝ) + M.card = (k : ℝ) + k := by exact_mod_cast pm.trans hk
    unfold g at z
    rw [sum_sub_distrib,sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at z
    change (∑ j ∈ S, f j) - ((P.card : ℝ)*s + M.card * (-(s : ℝ))) = 0 at z
    linear_combination tr - z + (s : ℝ)*c
  refine ⟨s,l,u,Int.natCast_dvd_natCast.mp ⟨(k : ℤ)-P.card,?_⟩⟩
  push_cast
  exact_mod_cast eq

private lemma arithmetic {s : ℕ} (hq : 5 ≤ q) (l : q ≤ s^2+2) (u : s^2 ≤ q+2)
    (div : 2*s ∣ q+1) : q = 11 ∨ IsSquare (q+1) := by
  have hs : 2 ≤ s := by nlinarith
  have a : s ∣ q+1 := dvd_trans (dvd_mul_left s 2) div
  have b : s ∣ s^2 := dvd_pow_self s (by decide)
  rcases lt_trichotomy (q+1) (s^2) with h|h|h
  · have d : s ∣ 1 := by rw [← show s^2-(q+1) = 1 by omega]; exact Nat.dvd_sub b a
    have := Nat.eq_one_of_dvd_one d
    omega
  · exact Or.inr ⟨s,by rw [h,pow_two]⟩
  have d := Nat.dvd_sub a b
  have c := Nat.le_of_dvd (by omega : 0 < q+1-s^2) d
  have small : s = 2 ∨ s = 3 := by omega
  rcases small with rfl|rfl <;> norm_num at l u div d c <;> omega

include G in
private lemma necessary : q = 11 ∨ IsSquare (q+1) := by
  let h := symmetric G
  obtain ⟨p,hp,rest⟩ := principal G h
  have ev : Even (univ.erase p).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,G.order]
    obtain ⟨k,hk⟩ := G.odd
    refine ⟨2*k^2+3*k+2,?_⟩
    rw [hk,Nat.add_sub_assoc (by decide : 1 ≤ 3)]
    norm_num
    ring
  have tr : (∑ i ∈ univ.erase p, h.eigenvalues i) + ((q : ℝ)+1) = 0 := by
    rw [← hp,sum_erase_add _ _ (mem_univ p)]
    simpa using h.trace_eq_sum_eigenvalues.symm.trans G.traceA
  obtain ⟨s,l,u,d⟩ := traceDivisor _ _ G.hq ev tr
    (fun i hi => mode G h p hp i (rest i (mem_erase.mp hi).1))
  exact arithmetic G.hq l u d

private lemma primePower {q : ℕ} (hq : 4 ≤ q) (hpp : IsPrimePow q) :
    ¬ (Odd q ∧ IsSquare (q+1)) := by
  rintro ⟨⟨k,hk⟩,s,hs⟩
  have es : Even s := (Nat.even_mul.mp (show Even (s*s) from
    ⟨k+1,by omega⟩)).elim id id
  obtain ⟨r,hr⟩ := es
  have sr : 3 ≤ s := by nlinarith
  have cp : Nat.Coprime (s-1) (s+1) := by
    rw [show s+1 = (s-1)+2 by omega,Nat.coprime_self_add_right,Nat.coprime_two_right]
    exact ⟨r-1,by omega⟩
  have fac : q = (s-1)*(s+1) := by
    rw [Nat.sub_mul,one_mul]
    rw [Nat.mul_add,mul_one]
    omega
  have lt : s+1 < q := by nlinarith
  rcases (cp.isPrimePow_dvd_mul hpp).mp (dvd_of_eq fac) with a|a <;>
    have := Nat.le_of_dvd (by omega) a <;> omega

end
end FRS7Complete

theorem r_c4_book_frs7_odd_complete (q : ℕ) (hq : 5 ≤ q) (hodd : Odd q)
    (h11 : q ≠ 11) (hsq : ¬ IsSquare (q + 1)) :
    C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False := by
  intro G
  exact (FRS7Complete.necessary (OddFRS.ofBook hq hodd G)).elim h11 hsq

theorem r_c4_book_frs7_all_complete (q : ℕ) (hq : 4 ≤ q) (h11 : q ≠ 11)
    (hsq : ¬ (Odd q ∧ IsSquare (q + 1))) :
    C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False := by
  rcases Nat.even_or_odd q with ev|od
  · exact r_c4_book_frs7_even_le q ev hq
  have h : 5 ≤ q := by obtain ⟨k,hk⟩ := od; omega
  exact r_c4_book_frs7_odd_complete q h od h11 (fun hs => hsq ⟨od,hs⟩)

theorem r_c4_book_frs7_all_prime_powers_le (q : ℕ) (hq : 4 ≤ q)
    (hpp : IsPrimePow q) (h11 : q ≠ 11) :
    C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False :=
  r_c4_book_frs7_all_complete q hq h11 (FRS7Complete.primePower hq hpp)

theorem r_c4_book_frs7_all_prime_powers_window (q : ℕ) (hq : 4 ≤ q)
    (hpp : IsPrimePow q) (h11 : q ≠ 11) :
    Nonempty (C4BookGraph (q^2 + q + 1) (q^2 - q + 1)) ∧
    (C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False) := by
  refine ⟨?_,r_c4_book_frs7_all_prime_powers_le q hq hpp h11⟩
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff q).mp hpp
  exact r_c4_book_prime_power_frs7_ge p a hp ha (by omega)

namespace FRS7Complete

open scoped Classical in
/-- Parameters below n covered by the exclusion theorem. -/
noncomputable def indices (n : ℕ) : Finset ℕ :=
  (range n).filter fun q => 4 ≤ q ∧ q ≠ 11 ∧ ¬ (Odd q ∧ IsSquare (q+1))

theorem mem_indices_iff {q n : ℕ} : q ∈ indices n ↔
    q < n ∧ 4 ≤ q ∧ q ≠ 11 ∧ ¬ (Odd q ∧ IsSquare (q+1)) := by
  simp [indices]

theorem mem_indices {q n : ℕ} (h : q ∈ indices n) :
    q < n ∧ 4 ≤ q ∧ (C4BookGraph (q^2 + q + 3) (q^2 - q + 1) → False) := by
  obtain ⟨lt,hq,h11,hsq⟩ := mem_indices_iff.mp h
  exact ⟨lt,hq,r_c4_book_frs7_all_complete q hq h11 hsq⟩

private lemma count (n : ℕ) : (indices n).card ≤ n ∧ n ≤ (indices n).card + n.sqrt + 6 := by
  let small := insert 11 (range 4)
  let squares := (range (n.sqrt+1)).image fun s => s^2-1
  have cover : range n ⊆ indices n ∪ (small ∪ squares) := by
    intro q hq
    have lt := mem_range.mp hq
    by_cases h : q ∈ small
    · exact mem_union_right _ (mem_union_left _ h)
    have h11 : q ≠ 11 := fun e => h (mem_insert.mpr (.inl e))
    have low : 4 ≤ q := le_of_not_gt fun l =>
      h (mem_insert.mpr (.inr (mem_range.mpr l)))
    by_cases a : Odd q ∧ IsSquare (q+1)
    · obtain ⟨_,s,hs⟩ := a
      have b : s ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨s,mem_range.mpr (by omega),by rw [pow_two,← hs]; omega⟩))
    exact mem_union_left _ (mem_indices_iff.mpr ⟨lt,low,h11,a⟩)
  have a : (indices n).card ≤ (range n).card := card_le_card (filter_subset _ _)
  have b := (card_le_card cover).trans (card_union_le _ _)
  have c := card_union_le small squares
  have d : squares.card ≤ (range (n.sqrt+1)).card := card_image_le
  have e : small.card = 5 := by decide
  rw [card_range] at a b d
  omega

end FRS7Complete

open Filter Topology FRS7Complete in
theorem r_c4_book_frs7_density_one :
    Tendsto (fun n : ℕ => ((indices n).card : ℝ) / n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨u,hu⟩ := exists_nat_gt (7 / ε)
  refine ⟨(u+1)^2,fun n hn => ?_⟩
  have lm := Nat.le_sqrt'.mpr hn
  have pos : 0 < (n.sqrt : ℝ) := by exact_mod_cast (show 0 < n.sqrt by omega)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by nlinarith)
  obtain ⟨up,lo⟩ := count n
  have a : ((indices n).card : ℝ) ≤ n := by exact_mod_cast up
  have b : (n : ℝ) ≤ (indices n).card + 7*(n.sqrt : ℝ) := by
    exact_mod_cast (show n ≤ (indices n).card + 7*n.sqrt by omega)
  have c : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have d : 7 < (n.sqrt : ℝ)*ε := (div_lt_iff₀ he).mp
    (hu.trans_le (by exact_mod_cast (show u ≤ n.sqrt by omega)))
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ np]
    linarith only [b,mul_lt_mul_of_pos_right d pos,mul_le_mul_of_nonneg_right c he.le]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ np]
  linarith [mul_pos np he]

theorem r_c4_b21_le_33 : C4BookGraph 33 21 → False :=
  r_c4_book_frs7_all_prime_powers_le 5 (by decide) (by decide : Nat.Prime 5).isPrimePow (by decide)

theorem r_c4_b157_le_185 : C4BookGraph 185 157 → False :=
  r_c4_book_frs7_all_prime_powers_le 13 (by decide) (by decide : Nat.Prime 13).isPrimePow (by decide)

theorem r_c4_b273_le_309 : C4BookGraph 309 273 → False :=
  r_c4_book_frs7_all_prime_powers_le 17 (by decide) (by decide : Nat.Prime 17).isPrimePow (by decide)

theorem r_c4_b343_le_383 : C4BookGraph 383 343 → False :=
  r_c4_book_frs7_all_prime_powers_le 19 (by decide) (by decide : Nat.Prime 19).isPrimePow (by decide)

theorem r_c4_b507_le_555 : C4BookGraph 555 507 → False :=
  r_c4_book_frs7_all_prime_powers_le 23 (by decide) (by decide : Nat.Prime 23).isPrimePow (by decide)

theorem r_c4_b703_le_759 : C4BookGraph 759 703 → False :=
  r_c4_book_frs7_all_prime_powers_le 27 (by decide) (Nat.prime_three.isPrimePow.pow (k := 3) (by decide)) (by decide)

theorem r_c4_b813_le_873 : C4BookGraph 873 813 → False :=
  r_c4_book_frs7_all_prime_powers_le 29 (by decide) (by decide : Nat.Prime 29).isPrimePow (by decide)

theorem r_c4_b931_le_995 : C4BookGraph 995 931 → False :=
  r_c4_book_frs7_all_prime_powers_le 31 (by decide) (by decide : Nat.Prime 31).isPrimePow (by decide)

theorem r_c4_b1333_le_1409 : C4BookGraph 1409 1333 → False :=
  r_c4_book_frs7_all_prime_powers_le 37 (by decide) (by decide : Nat.Prime 37).isPrimePow (by decide)
