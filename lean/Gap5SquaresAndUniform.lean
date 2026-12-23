import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import UniversalRamsey
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.IntervalCases

/-!
# Book graphs with gap five

For the bordered sign matrix B, write B² = 4(tI − K) with t = m + 5.
In the regular case K has row sum two. On the nonzero spectrum of K
congruences in the cyclotomic integers pair the two signs of B when t
is a square. Weighting by K² removes the zero eigenvalue of K.
For irregular graphs, mixed traces and the second moment of the row sums
of K restrict the total loss of degree.
-/

open Finset
open UniversalCompass
namespace UniversalCompass.BookGraph.SignedSpectrum

set_option maxHeartbeats 800000

section Multiplicity
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Evaluation at the two square roots agrees on vanishing polynomials.
private lemma pairedRoot (F : Subfield ℝ) (x : ℝ) (hx : x^2 ∈ F) (hn : x ∉ F)
    (p : ℤ[X]) : (p.map (Int.castRingHom ℝ)).IsRoot x ↔
      (p.map (Int.castRingHom ℝ)).IsRoot (-x) := by
  have e : ∃ a ∈ F, ∃ b ∈ F, (p.map (Int.castRingHom ℝ)).eval x = a+b*x ∧
      (p.map (Int.castRingHom ℝ)).eval (-x) = a-b*x := by
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a,F.intCast_mem a,0,F.zero_mem,by simp⟩
    | add p q hp hq =>
      obtain ⟨a,ha,b,hb,u,v⟩ := hp
      obtain ⟨c,hc,d,hd,w,z⟩ := hq
      refine ⟨_,F.add_mem ha hc,_,F.add_mem hb hd,?_⟩
      simp only [Polynomial.map_add,eval_add,u,v,w,z]
      constructor <;> ring
    | monomial n c ih =>
      obtain ⟨a,ha,b,hb,u,v⟩ := ih
      refine ⟨_,F.mul_mem hb hx,a,ha,?_⟩
      rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_mul,u,v,eval_X,eval_X]
      constructor <;> ring
  obtain ⟨a,ha,b,hb,u,v⟩ := e
  rw [IsRoot.def,IsRoot.def,u,v]
  by_cases z : b = 0
  · simp [z]
  constructor
  · intro h
    exact (hn (show x ∈ F by rw [show x = -a/b from (eq_div_iff z).2 (by linarith)]
                             exact F.div_mem (F.neg_mem ha) hb)).elim
  · intro h
    exact (hn (show x ∈ F by rw [show x = a/b from (eq_div_iff z).2 (by linarith)]
                             exact F.div_mem ha hb)).elim

private lemma pairedMult (F : Subfield ℝ) (x : ℝ) (hx : x^2 ∈ F) (hn : x ∉ F)
    (p : ℤ[X]) : rootMultiplicity x (p.map (Int.castRingHom ℝ)) =
      rootMultiplicity (-x) (p.map (Int.castRingHom ℝ)) := by
  by_cases z : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero z,Polynomial.map_C,rootMultiplicity_C,rootMultiplicity_C]
  by_cases r : (p.map (Int.castRingHom ℝ)).IsRoot x
  · have s := (pairedRoot F x hx hn p).mp r
    have d := pairedMult F x hx hn p.derivative
    rw [← derivative_map,derivative_rootMultiplicity_of_root r,
      derivative_rootMultiplicity_of_root s] at d
    by_cases q : p.map (Int.castRingHom ℝ) = 0
    · simp [q]
    have := (rootMultiplicity_pos q).mpr r
    have := (rootMultiplicity_pos q).mpr s
    omega
  rw [rootMultiplicity_eq_zero r,rootMultiplicity_eq_zero (mt (pairedRoot F x hx hn p).mpr r)]
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt z

private lemma pairedCount (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (F : Subfield ℝ) (x : ℝ)
    (hx : x^2 ∈ F) (hn : x ∉ F) :
    #{i | x = h.eigenvalues i} = #{i | -x = h.eigenvalues i} := by
  have e := pairedMult F x hx hn A.charpoly
  rw [← Matrix.charpoly_map,← count_roots,← count_roots,h.roots_charpoly_eq_eigenvalues,
    Multiset.count_map,Multiset.count_map] at e
  simp only [Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq] at e
  simpa [Finset.card,Finset.filter] using e

end Multiplicity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma rowTwo (f : ι → ℤ) (nn : ∀ i, 0 ≤ f i) (tot : ∑ i, f i = 2) :
    ∃ a b, ∀ j, f j = (if a = j then 1 else 0) + (if b = j then 1 else 0) := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by omega)
  let g := fun j => f j - (if a = j then 1 else 0)
  have gn (j) : 0 ≤ g j := by
    unfold g
    have := nn j
    split <;> subst_vars <;> omega
  have gt : ∑ j, g j = 1 := by simp [g,sum_sub_distrib,tot]
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, g j ≠ 0 by omega)
  have r (j) : 0 ≤ g j - (if b = j then 1 else 0) := by
    have := gn j
    split <;> subst_vars <;> omega
  have h := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => r j)).mp
    (by simp [sum_sub_distrib,gt])
  exact ⟨a,b,fun j => by have e := h j (mem_univ j); unfold g at e; omega⟩

end UniversalCompass.BookGraph.SignedSpectrum

namespace UniversalCompass.BookGraph
open SignedSpectrum
variable {N m n : ℕ}

private lemma even_sym (M : Fin N → Fin N → ℤ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 0) :
    Even (∑ i, ∑ j, M i j) := by
  let f := fun i j => if i < j then M i j else 0
  have he (i j) : M i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.not_gt]
    · subst j; simp [f, hd]
    · simp [f, h, h.not_gt, hs j i]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]

private def inside (G : BookGraph N m n) (i : Fin N) :=
  ∑ j, G.A i j * ∑ k, G.A i k * G.E k j

private def defectSq (G : BookGraph N m n) (p : ℤ) (i : Fin N) :=
  ∑ j, (G.E i j - G.x p j)^2

private def incident (G : BookGraph N m n) (i : Fin N) :=
  ∑ j, G.A i j * G.E i j

private lemma inside_nn (G : BookGraph N m n) (i : Fin N) : 0 ≤ G.inside i := by
  have nn (j) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
  exact sum_nonneg fun j _ => mul_nonneg (nn j)
    (sum_nonneg fun k _ => mul_nonneg (nn k) (G.E_nonneg k j))

-- Sum the commutator on the red neighbours, then complete a square in each column.
private lemma neighbourhood (G : BookGraph N m n) (p : ℤ) (i : Fin N) :
    let t := G.x p i
    let c := (m : ℤ) - G.hC p
    G.inside i + G.defectSq p i + (G.aC p + 2*t)*G.incident i =
      (G.bC p + t)*(G.w i - G.T p) + (p + 2*t - c + G.aC p)*G.S p i -
      (G.hC p - t)*t + G.U p i + c*(p+t)*t := by
  intro t c
  have pt (j) :
      G.A i j * (∑ k, (G.A i k * G.E k j - G.E i k * G.A k j)) +
        G.E i j * G.A2 i j + (G.E i j - G.x p j)^2 +
        (G.aC p + 2*t)*(G.A i j * G.E i j) =
      (G.bC p + t)*G.E i j + G.x p j^2 - G.E i j * G.x p j +
        (G.S p i + c*t)*G.A i j - G.A i j * G.S p j - c*(G.A i j * G.x p j) := by
    rw [G.commutator_eq p]
    by_cases h : i = j
    · subst j
      simp [E, G.loopless]
    rw [G.A2_eq p, if_neg h]
    unfold t c aC
    rcases G.zero_one i j with e|e <;> rw [e] <;> ring
  have swap : (∑ j, G.A i j * ∑ k, G.E i k * G.A k j) = ∑ j, G.E i j * G.A2 i j := by
    simp only [A2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [G.symm j k]
    ring
  have e := sum_congr (s₁ := univ) rfl (fun j _ => pt j)
  simp only [sum_sub_distrib, mul_sub (G.A i _), sum_add_distrib, ← mul_sum, swap,
    G.A2x_identity p] at e
  have d : G.deg i = p + t := by unfold t x; ring
  unfold inside defectSq incident
  unfold t c at *
  unfold deg w T Q R S at *
  linear_combination e + ((∑ j, G.A i j * G.x p j) + ((m : ℤ) - G.hC p)*G.x p i)*d

private lemma convexInt (x : ℤ) : x ≤ x^2 := by
  rcases le_or_gt x 0 with h|h
  · exact h.trans (sq_nonneg _)
  nlinarith [show 1 ≤ x by omega]

section Red
variable (G : BookGraph (4*m + 11) m (m + 5))
local notation "V" => Fin (4*m + 11)
local notation "p" => (2*(m : ℤ)+4)
local notation "vN" => (4*(m : ℤ)+11)

private lemma params :
    G.bC p = m + 3 ∧ G.aC p = 4 ∧ G.hC p = m + 1 ∧ G.cC p = 2 ∧ G.LC p = -2 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma rowW (i : V) :
    G.w i = 2 + G.T p - 2*G.x p i - G.x p i^2 - 2*G.S p i := by
  rw [G.compass_row p, G.params.2.2.2.1, G.params.2.2.2.2]
  ring

private lemma degreeBudget : G.T p < vN ∧ G.Q p ≤ vN := by
  have ht : G.T p ≤ G.Q p := sum_le_sum fun i _ => convexInt _
  have hw : 0 ≤ G.W := sum_nonneg fun i _ => G.w_nonneg i
  rw [G.compass_global p, G.params.2.2.2.1, G.params.2.2.2.2] at hw
  push_cast at hw
  have bound : 0 ≤ 2*vN + G.T p - 3*G.Q p := by linarith only [hw]
  obtain ⟨d,hd⟩ := even_sym G.A G.symm G.loopless
  have he : (∑ i, G.deg i) = 2*d := by rw [two_mul]; exact hd
  have e : G.T p = (∑ i, G.deg i) - vN*p := by
    simp [T, x, sum_sub_distrib]
  rw [he] at e
  have evenT : G.T p = 2*(d - vN*((m : ℤ)+2)) := by rw [e]; ring
  omega

private lemma redSum (i : V) (hi : 1 ≤ G.x p i) :
    let t := G.x p i
    2*G.defectSq p i ≤ 3*(G.T p - G.w i) + 2*G.U p i -
      (2*m+9+2*t)*(t^2+2*t-2) - (6*m+10)*t := by
  intro t
  have hr : 0 ≤ G.incident i := by
    apply sum_nonneg
    intro j _
    rcases G.zero_one i j with e|e <;> simp [e, G.E_nonneg]
  have e := G.neighbourhood p i
  obtain ⟨b,a,h,_⟩ := G.params
  dsimp only at e
  rw [a,b,h] at e
  unfold t
  have nn := add_nonneg (G.inside_nn i) (mul_nonneg (by omega : 0 ≤ 4 + 2*G.x p i) hr)
  linear_combination 2*e + (2*m+9+2*G.x p i)*(G.rowW i) + 2*nn

private lemma offsetNonpositive (v : V) : G.x p v ≤ 0 := by
  obtain ⟨ht,hq⟩ := G.degreeBudget
  have mx (i : V) : G.x p i ≤ 1 := by
    by_contra! h
    have le : G.T p - G.w i ≤ G.defectSq p i := by
      rw [T, w, ← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      linarith only [convexInt (G.x p j - G.E i j)]
    have u : G.U p i ≤ G.Q p := by
      apply sum_le_sum
      intro j _
      rcases G.zero_one i j with e|e <;> simp [e, sq_nonneg]
    have a : 6 ≤ G.x p i^2 + 2*G.x p i - 2 := by nlinarith [show 2 ≤ G.x p i by omega]
    have b := mul_le_mul_of_nonneg_left a (by omega : 0 ≤ 2*(m : ℤ)+9+2*G.x p i)
    have c := mul_le_mul_of_nonneg_left (show 2 ≤ G.x p i by omega) (by omega : 0 ≤ 6*(m : ℤ)+10)
    have e := G.redSum i (by omega)
    dsimp only at e
    linarith only [e, le, u, b, c, ht, hq, G.w_nonneg i, h, Nat.cast_nonneg (α := ℤ) m]
  by_contra! h
  have hv : G.x p v = 1 := by have := mx v; omega
  have le : G.Q p - G.w v ≤ G.defectSq p v := by
    rw [Q, w, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    nlinarith [convexInt (G.E v j), mul_nonneg (G.E_nonneg v j) (sub_nonneg.mpr (mx j))]
  have u : G.U p v - G.S p v ≤ G.Q p - G.T p := by
    rw [U,S,Q,T,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one v j with e|e <;> rw [e] <;> linarith [convexInt (G.x p j)]
  have e := G.redSum v h
  dsimp only at e
  have r := G.rowW v
  rw [hv] at e r
  linarith only [e,r,u,le,ht,G.w_nonneg v]

end Red

private def other (G : BookGraph N m n) : BookGraph N n m where
  A i j := if i = j then 0 else 1 - G.A i j
  symm i j := by
    by_cases h : i = j
    · subst j; rfl
    rw [if_neg h, if_neg (Ne.symm h), G.symm]
  loopless i := by simp
  zero_one i j := by
    rcases G.zero_one i j with e|e <;> split <;> omega
  red_book i j ne h := by
    rw [if_neg ne] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (G.blue_book i j ne (by omega))
    intro k _
    by_cases ki : k = i
    · subst k; simp
    by_cases kj : k = j
    · subst k; simp
    rcases G.zero_one i k with a|a <;> rcases G.zero_one k j with b|b <;>
      simp [ki, Ne.symm ki, kj, a, b]
  blue_book i j ne h := by
    rw [if_neg ne] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (G.red_book i j ne (by omega))
    intro k _
    by_cases ki : k = i
    · subst k; simp [G.loopless]
    by_cases kj : k = j
    · subst k; simp [G.loopless]
    rcases G.zero_one i k with a|a <;> rcases G.zero_one k j with b|b <;>
      simp [ki, Ne.symm ki, kj, a, b]

section Blue
local notation "V" => Fin (4*m + 11)
local notation "q" => (2*(m : ℤ)+6)
variable (H : BookGraph (4*m + 11) (m + 5) m)

private def blueTerm (i j : V) :=
  (H.E i j - H.x q j)^2 + (2*H.x q i - 2)*(H.A i j * H.E i j) +
    H.A i j * H.x q j - H.A i j * H.x q j^2

private lemma blueBalance (i : V) :
    let t := H.x q i
    H.inside i + ∑ j, H.blueTerm i j = t^2 - (t-2)*(t+1)*(t+m+2) := by
  intro t
  have par : H.bC q = m+2 ∧ H.aC q = -2 ∧ H.hC q = m+4 ∧ H.cC q = 2 ∧ H.LC q = 0 := by
    dsimp [cC, LC, aC, hC, bC]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨b,a,h,c,l⟩ := par
  have e := H.neighbourhood q i
  have r := H.compass_row q i
  dsimp only at e
  rw [b,a,h] at e
  push_cast at e
  rw [c,l] at r
  unfold t blueTerm
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  unfold defectSq incident S U at e
  unfold S at r
  linear_combination e + ((m : ℤ)+2+H.x q i)*r

private lemma blueCost (i j : V) (nn : 0 ≤ H.x q j) (le : H.x q j ≤ H.x q i)
    (hi : 2 ≤ H.x q i) : 0 ≤ H.blueTerm i j := by
  unfold blueTerm
  rcases H.zero_one i j with a|a
  · simp [a, sq_nonneg]
  rw [a]
  by_cases y : H.x q j = H.x q i
  · rw [y]
    nlinarith [sq_nonneg (H.E i j - 1)]
  linarith only [nn, sq_nonneg (H.E i j),
    mul_nonneg (show 0 ≤ H.x q i - H.x q j - 1 by omega) (H.E_nonneg i j)]

private lemma blueMax (nn : ∀ i, 0 ≤ H.x q i) (v : V) : H.x q v ≤ 2 := by
  obtain ⟨i,_,mx⟩ := exists_max_image univ (H.x q) ⟨v, mem_univ _⟩
  apply (mx v (mem_univ v)).trans
  by_contra! h
  have lo := single_le_sum (f := H.blueTerm i) (fun j hj => H.blueCost i j (nn j)
    (mx j hj) (by omega)) (mem_univ i)
  have d : H.blueTerm i i = H.x q i^2 := by simp [blueTerm, H.loopless, E]
  rw [d] at lo
  have e := H.blueBalance i
  dsimp only at e
  have hp : 0 < (H.x q i - 2)*(H.x q i + 1)*(H.x q i + m + 2) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith only [lo, e, hp, H.inside_nn i]

variable (G : BookGraph (4*m + 11) m (m + 5))

private lemma reverseOffset (i : V) : G.other.x q i = -G.x (2*m+4) i := by
  have pt (j) : G.other.A i j = 1 - G.A i j - (if i = j then 1 else 0) := by
    by_cases e : i = j
    · subst j; simp [other, G.loopless]
    simp [other,e]
  simp only [x, deg, pt, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma offsetRange (i : V) :
    -2 ≤ G.x (2*m+4) i ∧ G.x (2*m+4) i ≤ 0 := by
  have up := G.offsetNonpositive
  have lo := G.other.blueMax (fun j => by rw [G.reverseOffset]; exact neg_nonneg.mpr (up j)) i
  rw [G.reverseOffset] at lo
  exact ⟨by omega,up i⟩

-- Equality in the blue bound forces the entire blue neighbourhood to have zero deficit.
private lemma blueEquality (nn : ∀ j, 0 ≤ H.x q j) (i : V) (hi : H.x q i = 2) :
    (∀ j, i ≠ j → H.E i j = H.x q j) ∧
    (∀ j, H.A i j = 1 → H.x q j = 0 ∧ H.w j = 0) := by
  have zero (j : V) (ne : i ≠ j) : H.blueTerm i j = 0 := by
    have nonneg (k : V) (_ : k ∈ univ) : 0 ≤ H.blueTerm i k :=
      H.blueCost i k (nn k) (hi.symm ▸ H.blueMax nn k) hi.ge
    have lo := single_le_sum (f := H.blueTerm i) (s := univ.erase i)
      (fun k _ => nonneg k (mem_univ _)) (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)
    have e := H.blueBalance i
    have d : H.blueTerm i i = H.x q i^2 := by simp [blueTerm, H.loopless, E]
    dsimp only at e
    rw [← add_sum_erase _ _ (mem_univ i), d, hi] at e
    linarith only [lo, e, H.inside_nn i, nonneg j (mem_univ j)]
  have z (j : V) (a : H.A i j = 1) : H.x q j = 0 ∧ H.E i j = 0 := by
    have ne : i ≠ j := by rintro rfl; rw [H.loopless] at a; omega
    have e := zero j ne
    unfold blueTerm at e
    rw [a,hi] at e
    have y := H.blueMax nn j
    have b := nn j
    have d := H.E_nonneg i j
    have : H.x q j = 0 := by
      by_contra bad
      rcases (show H.x q j = 1 ∨ H.x q j = 2 by omega) with f|f <;>
        rw [f] at e <;> nlinarith [sq_nonneg (H.E i j - 1)]
    rw [this] at e
    exact ⟨this,by nlinarith⟩
  have ex (j : V) (ne : i ≠ j) : H.E i j = H.x q j := by
    rcases H.zero_one i j with a|a
    · have e := zero j ne
      simp [blueTerm,a] at e
      exact sub_eq_zero.mp e
    exact (z j a).2.trans (z j a).1.symm
  have sx : H.S q i = 0 ∧ H.U q i = 0 := by
    constructor <;> apply sum_eq_zero <;> intro j _ <;>
      rcases H.zero_one i j with a|a
    · simp [a]
    · simp [a,(z j a).1]
    · simp [a]
    · simp [a,(z j a).1]
  have r : H.R q i = H.Q q - 4 := by
    rw [R, Q, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => H.x q j^2) (mem_univ i)]
    have e : (∑ j ∈ univ.erase i, H.E i j * H.x q j) =
        ∑ j ∈ univ.erase i, H.x q j^2 := by
      apply sum_congr rfl
      intro j hj
      rw [ex j (mem_erase.mp hj).1.symm, pow_two]
    rw [e,hi,show H.E i i = 0 by simp [E]]
    ring
  have w := H.compass_row q i
  have a := H.two_Aw_identity q i
  rw [hi, sx.1] at w
  rw [hi,sx.2,r,w] at a
  have aw : (∑ j, H.A i j * H.w j) = 0 := by
    dsimp [cC, LC, aC, hC, bC] at a
    linarith only [a]
  refine ⟨ex, fun j edge => ⟨(z j edge).1, ?_⟩⟩
  have lo := single_le_sum (f := fun k => H.A i k * H.w k) (s := univ)
    (fun k _ => mul_nonneg (by rcases H.zero_one i k with f|f <;> omega) (H.w_nonneg k)) (mem_univ j)
  rw [aw,edge,one_mul] at lo
  exact le_antisymm lo (H.w_nonneg j)

private lemma otherDeficit (i j : V) : G.other.E i j = G.E i j := by
  by_cases ne : i = j
  · subst j; simp [E]
  have pt (k : V) : G.other.A i k * G.other.A k j =
      G.A i k * G.A k j + 1 - G.A i k - G.A j k -
      (if i = k then 1 - G.A i j else 0) - (if k = j then 1 - G.A i j else 0) := by
    by_cases h : i = k
    · subst k; simp [other, ne, G.loopless, G.symm j i]
    by_cases f : k = j
    · subst k; simp [other, ne, G.loopless]
    simp only [other, h, f, if_false, G.symm j k]
    ring
  have pair : G.other.A2 i j = G.A2 i j + ↑(4*m+11) - G.deg i - G.deg j -
      (1 - G.A i j) - (1 - G.A i j) := by
    simp only [A2, deg, pt, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq',
      mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have d (k : V) : G.other.deg k = 4*m + 10 - G.deg k := by
    have e := G.reverseOffset k
    unfold x at e
    linarith
  have b : G.other.A i j = 1 - G.A i j := if_neg ne
  unfold E
  rw [if_neg ne,if_neg ne,b,pair,d,d]
  rcases G.zero_one i j with a|a <;> norm_num [a] <;> ring

private lemma bottomSaturation (i : V) (hi : G.x (2*m+4) i = -2) :
    (∀ j, i ≠ j → G.E i j = -G.x (2*m+4) j) ∧
    (∀ j, i ≠ j → G.A i j = 0 → G.x (2*m+4) j = 0 ∧ G.w j = 0) := by
  have nn (j) : 0 ≤ G.other.x q j := by
    rw [G.reverseOffset]
    exact neg_nonneg.mpr (G.offsetNonpositive j)
  obtain ⟨e,z⟩ := G.other.blueEquality nn i (by rw [G.reverseOffset,hi]; decide)
  refine ⟨fun j ne => by rw [← G.otherDeficit, e j ne, G.reverseOffset], ?_⟩
  intro j ne a
  have b : G.other.A i j = 1 := by simp [other,ne,a]
  simpa only [G.reverseOffset,neg_eq_zero,w,G.otherDeficit] using z j b

end Blue

variable (G : BookGraph (4*m + 11) m (m + 5))
local notation "V" => Fin (4*m + 11)
local notation "p" => (2*(m : ℤ) + 4)
local notation "vN" => (4*(m : ℤ) + 11)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma totalW : G.W = 2*vN + G.T p - 3*G.Q p := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private def B : Option V → Option V → ℤ
  | none, none => -1
  | none, some _ | some _, none => 1
  | some i, some j => 2*G.A i j - 1 + if i = j then 4+2*G.x p i else 0

private def K : Option V → Option V → ℤ
  | none, none => 2
  | none, some i | some i, none => -G.x p i
  | some i, some j => G.E i j - if i = j then G.x p i ^ 2 + 3*G.x p i else 0

private lemma symB (i j) : G.B i j = G.B j i := by
  cases i <;> cases j <;> simp only [B]
  rw [G.symm]; split_ifs <;> simp_all
private lemma symK (i j) : G.K i j = G.K j i := by
  cases i <;> cases j <;> simp only [K]
  rw [G.E_symm]; split_ifs <;> simp_all

private lemma border (i : V) :
    ∑ k, G.B (some i) k * G.B k none = -4*G.K (some i) none := by
  rw [Fintype.sum_option]
  simp only [B,K,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,
    if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ + (2*G.deg i - _ + _) = _
  rw [G.dx]
  push_cast; ring

private lemma squareB (i j) :
    ∑ k, G.B i k * G.B k j = (if i = j then vN+9 else 0) - 4*G.K i j := by
  cases i with
  | none =>
    cases j with
    | none => simp [Fintype.sum_option,B,K]; ring
    | some j =>
      simp only [reduceCtorEq,if_false,zero_sub,← neg_mul]
      rw [G.symK,← G.border]
      exact sum_congr rfl fun k _ => by rw [G.symB none k,G.symB k (some j),mul_comm]
  | some i =>
    cases j with
    | none => simpa using G.border i
    | some j =>
      let a := fun k => 4+2*G.x p k
      have prod (k : V) : G.B (some i) (some k) * G.B (some k) (some j) =
          4*(G.A i k*G.A k j)-2*G.A i k-2*G.A k j+1 +
          (if i = k then a i * G.B (some k) (some j) else 0) +
          (if k = j then (2*G.A i k-1)*a j else 0) := by
        simp only [B,a]
        split_ifs <;> subst_vars <;> ring
      have col : ∑ k, G.A k j = G.deg j := sum_congr rfl fun k _ => G.symm k j
      rw [Fintype.sum_option]
      simp only [prod,sum_add_distrib,sum_sub_distrib,← mul_sum,col,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true,Option.some.injEq]
      change _ + (4*G.A2 i j - 2*G.deg i - _ + _ + _ + _) = _
      rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,G.dx,G.dx]
      simp only [B,K,a]
      push_cast
      by_cases e : i = j
      · subst j
        simp [G.loopless]; ring
      simp only [if_neg e]; ring

private lemma nonnegK (i j) : 0 ≤ G.K i j := by
  cases i with
  | none => cases j with
    | none => exact show (0 : ℤ) ≤ 2 by decide
    | some j => exact neg_nonneg.mpr (G.offsetNonpositive j)
  | some i =>
    cases j with
    | none => exact neg_nonneg.mpr (G.offsetNonpositive i)
    | some j =>
      have := G.E_nonneg i j
      obtain ⟨ox,oy⟩ := G.offsetRange i
      simp only [K]
      interval_cases G.x p i <;> split <;> norm_num <;> omega

private lemma offB (i j) (ne : i ≠ j) : G.B i j = -1 ∨ G.B i j = 1 := by
  cases i with
  | none => cases j <;> simp_all [B]
  | some i =>
    cases j with
    | none => simp [B]
    | some j => simp only [B,if_neg (show i ≠ j by simpa using ne)]; have := G.zero_one i j; omega

end UniversalCompass.BookGraph

namespace UniversalCompass.BookGraph.SignedSpectrum
noncomputable section
open Polynomial
open scoped IntermediateField
set_option maxHeartbeats 800000

private abbrev Cycl := ↥(algebraicClosure ℚ ℂ)
local notation "L" => Cycl

local instance : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ

private lemma reciprocal {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (t : F) :
    ∃ z w : F, z+w = t ∧ z*w = 1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < 2)
  exact ⟨(t+r)/2,(t-r)/2,by ring,by linear_combination -hr/4⟩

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
    (sq : y^2 = (t : L) - cosine z) (ht : t % 4 ≤ 1) :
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
  obtain ⟨r,hr⟩ : ∃ r : ℕ, t = 4*r ∨ t = 4*r+1 := ⟨t/4,by omega⟩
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
    · exfalso
      apply twoNotUnit (r-4*(r : O)^2+2*r*v-w)
      apply Subtype.ext
      push_cast [co,cf]
      change 2*((r : L)-4*r^2+2*r*u-(w : L)) = 1
      linear_combination hw/2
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
  · have a : u^2-1 = 2*(2*r*u+r-4*r^2-(w : L)) := by linear_combination -hw/2
    have dv := lift 6 ((x^2-1)*x^2*(2*r*v+r-4*(r : O)^2-w)) (by
      push_cast [co,cf]
      change z^6-1 = 2*((z^2-1)*z^2*(2*r*u+r-4*r^2-(w : L)))
      linear_combination (z^2-1)*z^2*a - (z^2-1)*(z*u+z^2+1)*zu)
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

private lemma squareCosine {q t : ℕ} (ht : ∃ k : ℕ, 2 ≤ k ∧ t = k^2)
    (hq : 0 < q) (z : L) (hz : IsPrimitiveRoot z q)
    (y : L) (hy : y ∈ ℚ⟮cosine z⟯) (sq : y^2 = (t : L) - cosine z) :
    cosine z = 0 := by
  obtain ⟨k,hk,rfl⟩ := ht
  have iy : IsIntegral ℤ y := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [sq]; exact (isIntegral_natCast _).sub ((hz.isIntegral hq).add (hz.inv.isIntegral hq)))
  have rem : k^2 % 4 ≤ 1 := by
    rw [Nat.pow_mod]
    have b : k%4 ≤ 3 := by omega
    interval_cases k%4 <;> decide
  have six : z^6 = 1 ∨ cosine z = 0 := by
    rcases smallOrder hq z hz y (integralGen hq z hz y hy iy) _ sq rem with a|a|a
    · exact Or.inr a
    · exact Or.inl a
    have d := hz.dvd_of_pow_eq_one _ a
    have b := Nat.le_of_dvd (by decide : 0 < 5) d
    interval_cases q <;> first | (exfalso; exact (by decide : ¬ _ ∣ 5) d) | skip
    · have h := hz.pow_eq_one
      rw [pow_one] at h; simp [h]
    exact (fifth hz y hy _ (by nlinarith) sq).elim
  rcases six with a|a
  · have u : ∃ j : ℤ, j ≠ 0 ∧ -2 ≤ j ∧ j ≤ 2 ∧ cosine z = j := by
      have nz := hz.ne_zero hq.ne'
      have zu : z*cosine z = z^2+1 := by unfold cosine; rw [mul_add,mul_inv_cancel₀ nz,pow_two]
      have h : (cosine z-2)*(cosine z+2)*(cosine z-1)*(cosine z+1) = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero 4 nz)
        linear_combination (z^2-1)*a +
          (z*cosine z+z^2+1)*((z*cosine z)^2+(z^2+1)^2-5*z^2)*zu
      rcases mul_eq_zero.mp h with h|h
      · rcases mul_eq_zero.mp h with h|h
        · rcases mul_eq_zero.mp h with h|h
          · exact ⟨2,by decide,by decide,by decide,by push_cast; linear_combination h⟩
          exact ⟨-2,by decide,by decide,by decide,by push_cast; linear_combination h⟩
        exact ⟨1,by decide,by decide,by decide,by push_cast; linear_combination h⟩
      exact ⟨-1,by decide,by decide,by decide,by push_cast; linear_combination h⟩
    obtain ⟨j,nj,lj,uj,ej⟩ := u
    obtain ⟨p,r,ey⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ y).mp hy
    have fix (σ : L ≃ₐ[ℚ] L) : σ y = y := by simp only [ey,ej,map_div₀,← aeval_algHom_apply,map_intCast]
    obtain ⟨b,hb⟩ := fixedSquare y ((k : ℤ)^2-j) fix (by rw [sq,ej]; push_cast; rfl)
    have h : b ≤ -(k : ℤ)-1 ∨ b = -(k : ℤ) ∨ (-(k : ℤ)+1 ≤ b ∧ b ≤ (k : ℤ)-1) ∨
        b = k ∨ (k : ℤ)+1 ≤ b := by omega
    rcases h with l|l|l|l|l <;> exfalso <;>
      first | (apply nj; rw [l] at hb; linarith) | nlinarith [show (2 : ℤ) ≤ k by omega]
  exact a

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Traversing either of the two incidences multiplies the corresponding
-- complex amplitude by z. There are at most twice as many amplitudes as vertices.
private lemma orderBound {t : ℕ} (K : ι → ι → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 4*t-8) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (vec : ∀ i, ∑ j, (K i j : ℂ)*v j = (z+z⁻¹)*v i) :
    ∃ q, 0 < q ∧ q ≤ (8*t-16) ∧ IsPrimitiveRoot z q := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ (8*t-16) ∧ z^d = 1 by
    obtain ⟨d,hd,le,e⟩ := this
    have u := orderOf_dvd_of_pow_eq_one e
    exact ⟨orderOf z,Nat.pos_of_dvd_of_pos u hd,(Nat.le_of_dvd hd u).trans le,IsPrimitiveRoot.orderOf z⟩
  by_cases z2 : z^2 = 1
  · exact ⟨2,by decide,by have := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨nz.choose⟩); omega,z2⟩
  choose a b ab using fun i => rowTwo (K i) (nn i) (row i)
  have edge (i j) : 0 < K i j ↔ a i = j ∨ b i = j := by
    by_cases h : a i = j <;> by_cases k : b i = j <;> norm_num [ab,h,k]
  have val (i) : v (a i)+v (b i) = (z+z⁻¹)*v i := by
    have h := vec i
    simpa [ab,add_mul,ite_mul,sum_add_distrib] using h
  let f := fun i j => z*v i-v j
  let D := (univ.image fun i => f i (a i)) ∪ (univ.image fun i => f i (b i))
  have mem (i j) (e : 0 < K i j) : f i j ∈ D := by
    rcases (edge i j).mp e with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have step (i j r) (e : v j + v r = (z+z⁻¹)*v i) (hr : 0 < K i r) :
      z * f i j ∈ D := by
    have t : z*f i j = f r i := by
      unfold f
      linear_combination -z*e - v i*mul_inv_cancel₀ hz
    rw [t]
    exact mem r i (by rw [ks]; exact hr)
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
    · refine ⟨_,mem (a i) i (by rw [ks]; exact pos),?_⟩
      intro e
      unfold f at h e
      exact mul_ne_zero (sub_ne_zero.mpr z2) hi (by linear_combination z*h + e)
    exact ⟨_,mem i (a i) pos,h⟩
  have reach (n : ℕ) : z^n*x ∈ D := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc]; exact closed _ ih
  have card : D.card < (range (8*t-16+1)).card := by
    have h := card_union_le (univ.image fun i => f i (a i)) (univ.image fun i => f i (b i))
    have l := h.trans (add_le_add card_image_le card_image_le)
    rw [card_range]
    exact lt_of_le_of_lt l (by rw [card_univ]; omega)
  obtain ⟨j,hj,r,hr,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (hu : u ∈ range (8*t-16+1)) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ (8*t-16) ∧ z^d = 1 := by
    rw [mem_range] at hu
    exact ⟨u-l,by omega,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases ne.lt_or_gt with h|h
  · exact rep j r hr h e
  exact rep r j hj h e.symm

-- A non-paired square root would be in the real cyclotomic field.
private lemma exceptional {t q : ℕ} (ht : ∃ k : ℕ, 2 ≤ k ∧ t = k^2) (hq : 0 < q)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (x : ℝ)
    (link : (x : ℂ)^2 = 4*((t : ℂ)-(z+z⁻¹))) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ (x ^ 2 = 4*(t : ℝ)) := by
  let a : L := ⟨z,mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic
    ((hz.isIntegral hq).tower_top (A := ℚ)))⟩
  let incl := (algebraicClosure ℚ ℂ).val.toRingHom
  have ha : incl a = z := rfl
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
  · obtain ⟨y,hy,ey⟩ := Subfield.mem_map.mp (Subfield.mem_comap.mp hx)
    have e : (y/2)^2 = (t : L) - cosine a := by
      apply incl.injective
      rw [map_pow,map_div₀,map_ofNat,ey,map_sub,map_natCast,cosine,map_add,map_inv₀,ha]
      change ((x : ℂ)/2)^2 = _
      linear_combination link/4
    have c := squareCosine ht hq a root (y/2) (D.div_mem hy (by norm_num)) e
    have cz : z+z⁻¹ = 0 := by simpa [cosine,ha] using congrArg incl c
    rw [cz,sub_zero] at link
    exact Or.inr (by exact_mod_cast link)
  exact Or.inl ⟨F,sq,hx⟩

private lemma regularModes (A : Matrix ι ι ℤ) (K : ι → ι → ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : ∃ k : ℕ, 2 ≤ k ∧ t = k^2)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 4*t-8)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j)
    (j : ι) :
    (∀ i, ∑ r, (K i r : ℝ)*(h.eigenvectorUnitary : Matrix ι ι ℝ) r j =
      ((t : ℝ)-h.eigenvalues j^2/4)*(h.eigenvectorUnitary : Matrix ι ι ℝ) i j) ∧
    ((∃ F : Subfield ℝ, h.eigenvalues j ^ 2 ∈ F ∧ h.eigenvalues j ∉ F) ∨
      (h.eigenvalues j ^ 2 = 4*(t : ℝ))) := by
  let B := A.map (Int.castRingHom ℝ)
  let x := h.eigenvalues j
  let v : ι → ℝ := (h.eigenvectorBasis j).ofLp
  have bu (i) : ∑ r, B i r*v r = x*v i := by
    simpa [B,x,v,Matrix.mulVec,dotProduct] using congrFun (h.mulVec_eigenvectorBasis j) i
  have uu (i) : ∑ r, (B*B) i r * v r = x^2*v i := by
    simp only [Matrix.mul_apply,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,bu,mul_left_comm _ x,← mul_sum,bu]
    ring
  have kv (i) : ∑ r, (K i r : ℝ)*v r = ((t : ℝ)-x^2/4)*v i := by
    have e := uu i
    rw [show B*B = (A*A).map (Int.castRingHom ℝ) from Matrix.map_mul.symm] at e
    simp only [Matrix.map_apply,sq,map_sub,map_mul,map_ofNat,map_natCast,apply_ite
      (Int.castRingHom ℝ),map_zero,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,if_true,mul_assoc,← mul_sum] at e
    simp only [Int.coe_castRingHom] at e
    linarith only [e]
  refine ⟨kv,?_⟩
  obtain ⟨z,w,u,e⟩ := reciprocal ((t : ℂ)-(x : ℂ)^2/4)
  have nz : z ≠ 0 := left_ne_zero_of_mul_eq_one e
  have a : z+z⁻¹ = (t : ℂ)-(x : ℂ)^2/4 := by rwa [show w = z⁻¹ by exact eq_inv_of_mul_eq_one_right e] at u
  have nonzero : ∃ i, (v i : ℂ) ≠ 0 := by
    by_contra! bad
    exact (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero j)
      (funext fun i => Complex.ofReal_eq_zero.mp (bad i))
  have vc (i) : ∑ r, (K i r : ℂ)*(v r : ℂ) = (z+z⁻¹)*(v i : ℂ) := by
    rw [a]
    exact_mod_cast kv i
  obtain ⟨q,hq,_,hz⟩ := orderBound (t := t) K ks nn row bound (fun i => v i) nonzero z nz vc
  exact exceptional ht hq hz x (by rw [a]; ring)

-- Pair opposite signs on each fiber of the squared eigenvalue.
omit [DecidableEq ι] in
private lemma weightedSum (l : ι → ℝ) (t : ℝ)
    (rule : ∀ j, #{i | l j = l i} = #{i | -l j = l i} ∨ l j ^ 2 = 4*t) :
    ∑ i, (t-l i^2/4)*l i*(t-l i^2/4) = 0 := by
  let f (x : ℝ) := (t-x^2/4)*x*(t-x^2/4)
  have fiber (u : ℝ) (hu : u ∈ univ.image fun i => l i ^ 2) :
      ∑ i ∈ univ.filter (fun i => l i^2 = u), f (l i) = 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    by_cases nz : l j = 0
    · rw [nz]
      apply sum_eq_zero
      intro i hi
      have e := (mem_filter.mp hi).2
      have z : l i = 0 := by nlinarith
      simp [f,z]
    have neg : f (-l j) = -f (l j) := by unfold f; ring
    have eq (i) : (if l i^2 = l j^2 then f (l i) else 0) =
        (if l j = l i then f (l j) else 0) - (if -l j = l i then f (l j) else 0) := by
      by_cases a : l j = l i
      · rw [← a]; simp [show -l j ≠ l j by intro e; apply nz; linarith]
      by_cases b : -l j = l i
      · rw [← b]; simp [neg,show l j ≠ -l j by intro e; apply nz; linarith]
      have r : l i^2 ≠ l j^2 := by
        intro e
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with r|r
        · exact a r
        exact b (by linarith)
      simp [r,a,b]
    rw [sum_filter]
    simp only [eq,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    rcases rule j with cnt|e
    · rw [cnt,sub_self]
    have z : f (l j) = 0 := by unfold f; rw [e]; ring
    rw [z]; ring
  have e := sum_eq_zero fiber
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (fun j => l j^2) hi)] at e
  exact e

/-- The nonzero eigenspaces of K contribute zero to the trace of KBK. -/
theorem gap5_weighted_trace (A : Matrix ι ι ℤ) (K : ι → ι → ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : ∃ k : ℕ, 2 ≤ k ∧ t = k^2)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 4*t-8)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j) :
    (∑ i, ∑ j, ∑ r, K i j * A j r * K i r) = 0 := by
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  let B := A.map (Int.castRingHom ℝ)
  let D : Matrix ι ι ℝ := Matrix.of fun i j => (K i j : ℝ)
  let l := h.eigenvalues
  let u := fun j => (t : ℝ) - l j^2/4
  have mode := regularModes A K h t ht ks nn row bound sq
  have du (i j) : (D*U) i j = u j * U i j := (mode j).1 i
  have bu (i j) : (B*U) i j = l j * U i j := by
    simpa [B,U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct] using
      congrFun (h.mulVec_eigenvectorBasis j) i
  have op (i j) : (D*(B*(D*U))) i j = u j*l j*u j * U i j := by
    have bv (r) : (B*(D*U)) r j = u j*(l j*U r j) := by
      rw [← bu,Matrix.mul_apply,Matrix.mul_apply]
      simp_rw [du,mul_left_comm _ (u j),← mul_sum]
    rw [Matrix.mul_apply]
    simp_rw [bv,mul_left_comm (D i _) (u j),mul_left_comm (D i _) (l j),← mul_sum]
    change u j * (l j * (D*U) i j) = _
    rw [du]; ring
  have tr : (D*B*D).trace = 0 := by
    have id : U * star U = 1 := Unitary.coe_mul_star_self _
    have id' : star U * U = 1 := Unitary.coe_star_mul_self _
    calc
      _ = ((star U)*(D*B*D*U)).trace := by
        symm
        rw [Matrix.trace_mul_comm,Matrix.mul_assoc _ U,id,Matrix.mul_one]
      _ = ∑ j, u j*l j*u j := by
        apply sum_congr rfl
        intro j _
        have c : ∑ i, star U j i * U i j = 1 := by
          simpa only [Matrix.mul_apply,Matrix.one_apply,if_true] using congrArg (· j j) id'
        rw [Matrix.diag_apply,Matrix.mul_apply]
        simp only [Matrix.mul_assoc,op,mul_left_comm (star U _ _) (u j*l j*u j),← mul_sum,c,mul_one]
      _ = 0 := by
        apply weightedSum l (t : ℝ)
        intro j
        rcases (mode j).2 with ⟨F,a,b⟩|e
        · exact Or.inl (pairedCount A h F _ a b)
        exact Or.inr e
  rw [Matrix.mul_assoc] at tr
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,D,B,Matrix.map_apply,
    Matrix.of_apply,Int.coe_castRingHom] at tr
  simp only [mul_sum,← mul_assoc] at tr
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero]
  refine Eq.trans ?_ tr
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  rw [ks i r]

end
end UniversalCompass.BookGraph.SignedSpectrum

namespace UniversalCompass.BookGraph
open SignedSpectrum
variable {m : ℕ} (G : BookGraph (4*m+11) m (m+5))
local notation "V" => Fin (4*m+11)
local notation "p" => (2*(m : ℤ)+4)

/-- The order-four mode is immaterial for regular graphs. -/
theorem gap5_regular_cyclotomic (test : IsSquare (m+5))
    (reg : ∀ i, G.deg i = p) : False := by
  have z (i) : G.x p i = 0 := sub_eq_zero.mpr (reg i)
  have row (i) : ∑ j, G.K i j = 2 := by
    cases i with
    | none => simp [Fintype.sum_option,K,z]
    | some i =>
      have w := G.rowW i
      simp only [S,T,z,mul_zero,sum_const_zero] at w
      simpa [Fintype.sum_option,K,z,BookGraph.w] using w
  let A := Matrix.of G.B
  have h : (A.map (Int.castRingHom ℝ)).IsHermitian := by
    ext i j; simp [A,Matrix.conjTranspose_apply,G.symB j i]
  have sq (i j) : (A*A) i j = (if i = j then 4*(↑(m+5) : ℤ) else 0) - 4*G.K i j := by
    rw [show 4*(↑(m+5) : ℤ) = 4*m+11+9 by push_cast; ring]
    exact G.squareB i j
  obtain ⟨k,eq⟩ := test
  have ht : ∃ r : ℕ, 2 ≤ r ∧ m+5 = r^2 := ⟨k,by nlinarith,by rw [pow_two,eq]⟩
  have tr := gap5_weighted_trace A G.K h (m+5) ht G.symK G.nonnegK row
    (by rw [Fintype.card_option,Fintype.card_fin]; omega) sq
  let f (i) := ∑ j, ∑ r, G.K i j * G.B j r * G.K i r
  have fb : f none = -4 := by simp [f,Fintype.sum_option,K,B,z]
  have lb (i : V) : 4 ≤ f (some i) := by
    obtain ⟨a,b,e⟩ := rowTwo _ (G.nonnegK (some i)) (row (some i))
    have d : G.K (some i) none = 0 := by simp [K,z]
    rw [e] at d
    have diag (x : Option V) (ne : x ≠ none) : G.B x x = 3 := by
      cases x
      · contradiction
      simp [B,G.loopless,z]
    have da := diag a (by split_ifs at d <;> omega)
    have db := diag b (by split_ifs at d <;> omega)
    have edge : -1 ≤ G.B a b := by
      by_cases ab : a = b
      · rw [ab,db]; decide
      have := G.offB a b ab
      omega
    simp only [f,e,add_mul,mul_add,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
      sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    rw [G.symB b a]
    omega
  change ∑ i, f i = 0 at tr
  rw [Fintype.sum_option,fb] at tr
  have lower := sum_le_sum (s := univ) (fun i _ => lb i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  omega

/-- No regular book graph exists when m + 5 is a square. -/
theorem gap5_regular_uniform (sq : IsSquare (m+5))
    (reg : ∀ i j, G.deg i = G.deg j) : False := by
  apply G.gap5_regular_cyclotomic sq
  intro i
  have a (j) : G.x p j = G.x p i := by unfold x; rw [reg j i]
  have w : 0 ≤ G.W := sum_nonneg fun j _ => G.w_nonneg j
  rw [G.totalW] at w
  simp only [T,Q,a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  push_cast at w
  have u : 0 ≤ 2 + G.x p i - 3*G.x p i^2 := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*(m : ℤ)+11)
    linarith only [w]
  have := G.offsetNonpositive i
  have e : G.x p i = 0 := by nlinarith [convexInt (-G.x p i)]
  exact sub_eq_zero.mp e

theorem gap5_regular_square_exclusion (size : m = 20 ∨ m = 31 ∨ m = 44)
    (reg : ∀ i, G.deg i = p) : False := by
  apply G.gap5_regular_cyclotomic _ reg
  rcases size with rfl|rfl|rfl
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩

end UniversalCompass.BookGraph

namespace UniversalCompass.BookGraph.SignedSpectrum
set_option maxHeartbeats 1500000

-- A polynomial bound for the sign on two intervals disjoint from zero.
private lemma estimate (s y k : ℝ) (sp : 0 ≤ s) (yp : 0 ≤ y)
    (L₁ L₂ A₁ A₂ A₃ : ℝ)
    (mode : L₁ = 16 ∧ L₂ = 529 ∧ A₁ = 620 ∧ A₂ = 2200 ∧ A₃ = 45 ∨
      L₁ = 9 ∧ L₂ = 625 ∧ A₁ = 700 ∧ A₂ = 2700 ∧ A₃ = 140)
    (lo : L₁*s^2/25 ≤ y^2) (hi : y^2 ≤ L₂*s^2/400) (eq : 4*k = s^2-y^2) :
    (y*(A₁*s^2+A₂*k)-A₃*s^3)*(s+y)^2 ≤ 800*s^4*(y+2*s) ∧
    800*s^4*(y+2*s) ≤ (y*(A₁*s^2+A₂*k)+A₃*s^3)*(s+y)^2 := by
  rcases mode with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have l : 4*s/5 ≤ y := by nlinarith
    have u : y ≤ 23*s/20 := by nlinarith
    rw [show k = (s^2-y^2)/4 by linarith]
    constructor
    · have a := mul_nonneg (sq_nonneg (y-s))
        (show 0 ≤ 550*y^3+2200*y^2*s+3230*y*s^2+1965*s^3 by positivity)
      have b := mul_nonneg (show 0 ≤ 420*y-320*s by linarith) (pow_nonneg sp 4)
      linarith only [a,b]
    have a := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u))
      (show 0 ≤ 550*y^3+4345*y^2*s/2+24883*y*s^2/8+53809*s^3/32 by positivity)
    have b := mul_nonneg (show 0 ≤ 136189*y/3200-6393*s/800 by linarith) (pow_nonneg sp 4)
    linarith only [a,b]
  have l : 3*s/5 ≤ y := by nlinarith
  have u : y ≤ 5*s/4 := by nlinarith
  rw [show k = (s^2-y^2)/4 by linarith]
  constructor
  · have a := mul_nonneg (sq_nonneg (y-15*s/16))
      (show 0 ≤ 675*y^3+20925*y^2*s/8+924425*y*s^2/256+1906485*s^3/1024 by positivity)
    have b := mul_nonneg (show 0 ≤ 27171435*s/262144+1449455*y/65536 by positivity)
      (pow_nonneg sp 4)
    linarith only [a,b]
  have a := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u))
    (show 0 ≤ 675*y^3+10395*y^2*s/4+57623*y*s^2/16+583551*s^3/320 by positivity)
  have b := mul_nonneg (show 0 ≤ 1167513*y/6400-118147*s/1280 by linarith) (pow_nonneg sp 4)
  linarith only [a,b]

private lemma signError (s x k : ℝ) (sp : 0 ≤ s)
    (L₁ L₂ A₁ A₂ A₃ : ℝ)
    (mode : L₁ = 16 ∧ L₂ = 529 ∧ A₁ = 620 ∧ A₂ = 2200 ∧ A₃ = 45 ∨
      L₁ = 9 ∧ L₂ = 625 ∧ A₁ = 700 ∧ A₂ = 2700 ∧ A₃ = 140)
    (xl : L₁*s^2/25 ≤ x^2) (xu : x^2 ≤ L₂*s^2/400) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    -(A₃*s^3)*k^2 ≤ 100*s^4*e - A₁*s^2*(x*k^2) - A₂*(x*k^2*k) ∧
    100*s^4*e - A₁*s^2*(x*k^2) - A₂*(x*k^2*k) ≤ A₃*s^3*k^2 := by
  have approx (y : ℝ) (yp : 0 ≤ y) (eq : 4*k = s^2 - y^2) :
      (y*(A₁*s^2+A₂*k)-A₃*s^3)*k^2 ≤ 100*s^4*(s^3-s^2*y-2*y*k) ∧
      100*s^4*(s^3-s^2*y-2*y*k) ≤ (y*(A₁*s^2+A₂*k)+A₃*s^3)*k^2 := by
    obtain ⟨a,b⟩ := estimate s y k sp yp _ _ _ _ _ mode (by linarith) (by linarith) eq
    have d : 100*s^4*(s^3-s^2*y-2*y*k) = 50*s^4*(s-y)^2*(y+2*s) := by
      linear_combination -50*s^4*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    rw [d]
    constructor
    · linear_combination ((y*(A₁*s^2+A₂*k)-A₃*s^3)*q + mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)))/16
    linear_combination (mul_le_mul_of_nonneg_left b (sq_nonneg (s-y)) - (y*(A₁*s^2+A₂*k)+A₃*s^3)*q)/16
  dsimp only
  split
  · rename_i h
    obtain ⟨a,b⟩ := approx x h hk
    constructor <;> linarith only [a,b]
  · rename_i h
    obtain ⟨a,b⟩ := approx (-x) (by linarith) (by linarith)
    constructor <;> linarith only [a,b]

-- When B² = s²I - 4K, a B-eigenvalue x has K-eigenvalue (s²-x²)/4.
-- Summing the approximation over an even number of eigenvalues gives
-- an even signed multiplicity, with errors bounded by traces of K², BK² and BK³.
open Matrix in
private lemma spectralBound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (s : ℝ) (sp : 0 ≤ s)
    (sym : B.IsHermitian) (sq : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (L₁ L₂ A₁ A₂ A₃ : ℝ)
    (mode : L₁ = 16 ∧ L₂ = 529 ∧ A₁ = 620 ∧ A₂ = 2200 ∧ A₃ = 45 ∨
      L₁ = 9 ∧ L₂ = 625 ∧ A₁ = 700 ∧ A₂ = 2700 ∧ A₃ = 140)
    (lo : ∀ i, L₁*s^2/25 ≤ s^2 - 4*(∑ j, K i j))
    (hi : ∀ i, s^2 + 4*((∑ j, K i j)-2*K i i) ≤ L₂*s^2/400)
    (even : Even (Fintype.card ι)) :
    ∃ n : ℤ, let e := s^3*(2*(n : ℝ)) - s^2*B.trace - 2*(B*K).trace;
             -(A₃*s^3)*(K*K).trace ≤ 100*s^4*e - A₁*s^2*(B*(K*K)).trace - A₂*(K*K*B*K).trace ∧
             100*s^4*e - A₁*s^2*(B*(K*K)).trace - A₂*(K*K*B*K).trace ≤ A₃*s^3*(K*K).trace := by
  let l := sym.eigenvalues
  let k := fun i => (s^2-l i^2)/4
  let U := (sym.eigenvectorUnitary : Matrix ι ι ℝ)
  have bu (i j) : (B*U) i j = U i j * l j := by
    have e := congrFun (sym.mulVec_eigenvectorBasis j) i
    simpa [U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm] using e
  have ku (i j) : (K*U) i j = U i j * k j := by
    have e : ((B*B)*U) i j = U i j * l j ^ 2 := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [bu,← mul_assoc,← sum_mul]
      change (B*U) i j * l j = _
      rw [bu]; ring
    rw [Matrix.mul_apply] at e
    simp only [sq,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
      mul_assoc,← mul_sum] at e
    rw [Matrix.mul_apply]
    dsimp [k]
    linarith only [e]
  have range (j) : L₁*s^2/25 ≤ l j ^ 2 ∧ l j ^ 2 ≤ L₂*s^2/400 := by
    obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => |U i j|) univ_nonempty
    have pos : 0 < |U i j| := by
      by_contra! h
      have nz := (WithLp.ofLp_eq_zero 2).ne.mpr (sym.eigenvectorBasis.orthonormal.ne_zero j)
      apply nz
      funext a
      change U a j = 0
      exact abs_nonpos_iff.mp ((mx a (mem_univ _)).trans h)
    have pt (a) (_ : a ∈ univ) :
        |K i a * U a j - (if i = a then K i i * U i j else 0)| ≤
        (K i a - (if i = a then K i i else 0)) * |U i j| := by
      by_cases e : i = a
      · subst a; simp
      simp only [if_neg e,sub_zero,abs_mul,abs_of_nonneg (off i a e)]
      exact mul_le_mul_of_nonneg_left (mx a (mem_univ _)) (off i a e)
    have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum pt)
    rw [sum_sub_distrib,sum_ite_eq,if_pos (mem_univ i),← sum_mul,sum_sub_distrib,
      sum_ite_eq,if_pos (mem_univ i)] at b
    change |(K*U) i j - _| ≤ _ at b
    rw [ku,mul_comm (K i i),← mul_sub,abs_mul,mul_comm |U i j|] at b
    have r := abs_le.mp (le_of_mul_le_mul_right b pos)
    dsimp [k] at r
    constructor <;> linarith only [r.1,r.2,lo i,hi i]
  have tr (M : Matrix ι ι ℝ) (f : ι → ℝ) (e : ∀ i j, (M*U) i j = U i j*f j) :
      M.trace = ∑ j, f j := by
    have u : star U * U = 1 := Unitary.coe_star_mul_self _
    have v : U * star U = 1 := Unitary.coe_mul_star_self _
    have a : M*U = U*diagonal f := by ext i j; rw [e,mul_diagonal]
    calc
      M.trace = (star U * (M*U)).trace := by rw [trace_mul_cycle',← Matrix.mul_assoc,v,Matrix.one_mul]
      _ = _ := by rw [a,← Matrix.mul_assoc,u,Matrix.one_mul,trace_diagonal]
  have prod (M L : Matrix ι ι ℝ) (f g : ι → ℝ)
      (e : ∀ i j, (M*U) i j = U i j*f j) (d : ∀ i j, (L*U) i j = U i j*g j) (i j) :
      (M*L*U) i j = U i j*(f j*g j) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [d,← mul_assoc,← sum_mul]
    change (M*U) i j * g j = _
    rw [e]
  have kk (i j) : (K*K*U) i j = U i j*k j^2 := by rw [prod K K k k ku ku, pow_two]
  have bk (i j) : (K*K*B*K*U) i j = U i j*(l j*k j^2*k j) := by
    have mid := prod (K*K) B (fun j => k j^2) l kk bu
    rw [prod (K*K*B) K (fun j => k j^2*l j) k mid ku]
    ring
  let f := fun j => if 0 ≤ l j then (1 : ℝ) else -1
  obtain ⟨r,rr⟩ := even
  let a := fun j => if 0 ≤ l j then (1 : ℤ) else 0
  have cnt : 2*((((∑ j, a j) - (r : ℤ)) : ℤ) : ℝ) = ∑ j, f j := by
    have e (j) : f j = 2*(a j : ℝ)-1 := by unfold f a; split <;> norm_num
    simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,rr,nsmul_eq_mul]
    push_cast; ring
  refine ⟨(∑ j, a j) - r, ?_⟩
  dsimp only
  rw [cnt,tr B l bu,tr (B*K) (fun j => l j*k j) (prod B K l k bu ku), tr (K*K) (fun j => k j^2) kk,
    tr (B*(K*K)) (fun j => l j*k j^2) (prod B (K*K) l (fun j => k j^2) bu kk),
    tr (K*K*B*K) (fun j => l j*k j^2*k j) bk]
  have err (j) := signError s (l j) (k j) sp _ _ _ _ _ mode (range j).1 (range j).2 (by unfold k; ring)
  have p := sum_le_sum (s := univ) (fun j _ => (err j).1)
  have q := sum_le_sum (s := univ) (fun j _ => (err j).2)
  simp only [sum_sub_distrib,mul_assoc (2 : ℝ),← mul_sum] at p q
  exact ⟨p,q⟩

private lemma intSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : ι → ι → ℤ) (s : ℤ) (sp : 0 ≤ s)
    (sym : ∀ i j, B i j = B j i) (ks : ∀ i j, K i j = K j i)
    (sq : ∀ i j, ∑ k, B i k * B k j = (if i = j then s^2 else 0) - 4*K i j)
    (nn : ∀ i j, 0 ≤ K i j)
    (L₁ L₂ A₁ A₂ A₃ : ℤ)
    (mode : L₁ = 16 ∧ L₂ = 529 ∧ A₁ = 620 ∧ A₂ = 2200 ∧ A₃ = 45 ∨
      L₁ = 9 ∧ L₂ = 625 ∧ A₁ = 700 ∧ A₂ = 2700 ∧ A₃ = 140)
    (bounds : ∀ i, L₁*s^2 ≤ 25*(s^2 - 4*(∑ j, K i j)) ∧ 400*(s^2 + 4*((∑ j, K i j)-2*K i i)) ≤ L₂*s^2)
    (even : Even (Fintype.card ι)) (T R Q L H : ℤ)
    (t : ∑ i, B i i = T) (r : ∑ i, ∑ j, B i j*K i j = R)
    (q : ∑ i, ∑ j, K i j ^ 2 = Q)
    (l : ∑ i, (∑ j, ∑ k, K i j * B j k * K i k) = L)
    (high : ∑ i, ∑ j, ∑ r, ∑ t, K i j * K j r * B r t * K i t = H) :
    ∃ n : ℤ, let e := s^3*(2*n)-s^2*T-2*R;
      -(A₃*s^3)*Q ≤ 100*s^4*e-A₁*s^2*L-A₂*H ∧ 100*s^4*e-A₁*s^2*L-A₂*H ≤ A₃*s^3*Q := by
  let A : Matrix ι ι ℝ := Matrix.of fun i j => B i j
  let D : Matrix ι ι ℝ := Matrix.of fun i j => K i j
  have h : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,A,sym j i]
  have eq (i j) : (A*A) i j = (if i = j then (s : ℝ)^2 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,A,D,Matrix.of_apply]
    by_cases a : i = j <;> have v := sq i j <;> simp only [a,↓reduceIte] at v ⊢ <;> exact_mod_cast v
  have lo (i) : (L₁ : ℝ)*(s : ℝ)^2/25 ≤ (s : ℝ)^2 - 4*(∑ j, D i j) := by
    simp only [D,Matrix.of_apply]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 25)).mpr
    rw [mul_comm _ 25]
    exact_mod_cast (bounds i).1
  have hi (i) : (s : ℝ)^2 + 4*((∑ j, D i j)-2*D i i) ≤ (L₂ : ℝ)*(s : ℝ)^2/400 := by
    simp only [D,Matrix.of_apply]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 400)).mpr
    rw [mul_comm _ 400]
    exact_mod_cast (bounds i).2
  obtain ⟨n,e⟩ := spectralBound A D s (by exact_mod_cast sp) h eq
    (fun i j _ => by simp [D,nn]) L₁ L₂ A₁ A₂ A₃ (by exact_mod_cast mode) lo hi even
  have tt : A.trace = (T : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,A,Matrix.of_apply]
    exact_mod_cast t
  have rr : (A*D).trace = (R : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply]
    rw [← r]
    push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ks j i]
  have qq : (D*D).trace = (Q : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,D,Matrix.of_apply]
    rw [← q]
    push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ks j i,pow_two]
  have ll : (A*(D*D)).trace = (L : ℝ) := by
    rw [Matrix.trace_mul_cycle']
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply,mul_sum]
    simp_rw [show ∀ i j k, (K i j : ℝ) * ((B j k : ℝ)*K k i) = K i j * (B j k : ℝ)*K i k
      from fun i j k => by rw [ks k i,mul_assoc]]
    exact_mod_cast l
  have hh : (D*D*A*D).trace = (H : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply,sum_mul]
    rw [← high]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [ks _ i]
    conv_lhs =>
      arg 2
      ext r
      rw [sum_comm]
    rw [sum_comm]
  refine ⟨n,?_⟩
  dsimp only at e ⊢
  rw [tt,rr,qq] at e
  rw [ll,hh] at e
  exact_mod_cast e

end UniversalCompass.BookGraph.SignedSpectrum

namespace UniversalCompass.BookGraph
open SignedSpectrum
variable {m : ℕ} (G : BookGraph (4*m+11) m (m+5))
local notation "V" => Fin (4*m+11)
local notation "W'" => Option V
local notation "p" => (2*(m : ℤ)+4)
local notation "vN" => (4*(m : ℤ)+11)
set_option maxHeartbeats 1200000

private lemma traceB : ∑ i, G.B i i = 3*vN + 2*G.T p - 1 := by
  rw [Fintype.sum_option]
  simp [B,G.loopless,sum_add_distrib,← mul_sum,T]
  ring

private def massK (i : Option V) := ∑ j, G.K i j
private lemma totalMass : ∑ i, G.massK i = 2*vN+2-4*(G.Q p + G.T p) := by
  unfold massK
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option,K,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,
    sum_ite_eq,mem_univ,if_true,← mul_sum]
  have h := G.totalW
  unfold W BookGraph.w T Q at *
  linarith only [h]

private lemma totalOffset : 0 ≤ G.Q p + G.T p := by
  rw [Q,T,← sum_add_distrib]
  exact sum_nonneg fun i _ => by linarith only [convexInt (-G.x p i)]

private def rows := ∑ i, G.massK i ^ 2
private def normK := ∑ i, ∑ j, G.K i j ^ 2
private def moment := ∑ i, ∑ j, G.B i j*G.K i j
private def energy := ∑ i, ∑ j, ∑ k, G.K i j * G.B j k * G.K i k
private def higher := ∑ i, ∑ j, ∑ r, ∑ t, G.K i j * G.K j r * G.B r t * G.K i t

private lemma massPos (i) : 0 ≤ G.massK i := sum_nonneg fun _ _ => G.nonnegK _ _

private lemma entryBounds (i j) : -1 ≤ G.B i j ∧ G.B i j ≤ 3 := by
  by_cases ne : i = j
  · subst j
    cases i with
    | none => norm_num [B]
    | some i => simp only [B,G.loopless,if_true]; obtain ⟨ox,oy⟩ := G.offsetRange i; omega
  have := G.offB i j ne
  omega

private lemma topRow {k : ℤ} (h : G.T p = -2*k) : G.massK none = 2*k+2 := by
  simp only [massK,Fintype.sum_option,K,sum_neg_distrib]
  change 2 + -G.T p = _
  rw [h]; ring

private lemma rowBound {k : ℤ} (h : G.T p = -2*k) (i) :
    G.massK i ≤ 2*k+4 ∧ G.massK i - 2*G.K i i ≤ 2*k+2 ∧
    G.massK i ≤ 2*k+2 + 2*G.K i none := by
  cases i with
  | none => rw [G.topRow h,show G.K none none = 2 by rfl]; omega
  | some i =>
    have e : G.massK (some i) = G.w i - 4*G.x p i - G.x p i^2 := by
      simp [massK,Fintype.sum_option,K,BookGraph.w,sum_sub_distrib]; ring
    have a : G.T p ≤ G.S p i + G.x p i := by
      have h := sum_le_sum (s := univ) (fun j _ =>
        show G.x p j ≤ G.A i j*G.x p j + (if i = j then G.x p j else 0) by
          by_cases ij : i = j
          · subst j; simp [G.loopless]
          rw [if_neg ij]
          have := G.offsetNonpositive j
          rcases G.zero_one i j with u|u <;> rw [u] <;> omega)
      rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)] at h
      exact h
    have w := G.rowW i
    obtain ⟨ox,oy⟩ := G.offsetRange i

    rw [h] at a w
    rw [e]
    simp only [K,G.ed,if_true]
    interval_cases G.x p i <;> omega

private lemma rowSquares {k : ℤ} (h : G.T p = -2*k) :
    G.rows ≤ (2*k+2)*(∑ i, G.massK i) + 2*(2*k+4)*(2*k+2) := by
  have t := sum_le_sum (s := univ) (fun i _ =>
    show G.massK i^2 ≤ (2*k+2)*G.massK i + 2*(2*k+4)*G.K none i by
      rw [G.symK none i]
      linarith only [mul_le_mul_of_nonneg_right (G.rowBound h i).2.2 (G.massPos i),
        mul_le_mul_of_nonneg_right (G.rowBound h i).1 (G.nonnegK i none)])
  have b : ∑ i, G.K none i = 2*k+2 := G.topRow h
  rw [sum_add_distrib,← mul_sum,← mul_sum,b] at t
  exact t

private lemma momentBounds {k : ℤ} (h : G.T p = -2*k) :
    -2*vN-2+16*k ≤ G.moment ∧ G.moment ≤ 2*vN+2 := by
  have a (i j : V) :
      -G.E i j - (if i = j then 5*G.x p i+3*G.x p i^2 else 0) ≤
        G.B (some i) (some j)*G.K (some i) (some j) := by
    by_cases ne : i = j
    · subst j
      simp only [B,K,G.ed,G.loopless,if_true]
      obtain ⟨ox,oy⟩ := G.offsetRange i
      interval_cases G.x p i <;> norm_num
    simp only [B,K,if_neg ne,sub_zero,add_zero]
    linarith only [mul_nonneg (G.a0 i j) (G.E_nonneg i j)]
  have l := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => a i j))
  simp only [sum_sub_distrib,sum_neg_distrib,sum_ite_eq,mem_univ,if_true,sum_add_distrib,← mul_sum] at l
  constructor
  · unfold moment
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option,show ∀ i, G.B none (some i) = 1 from fun _ => rfl,
      show ∀ i, G.B (some i) none = 1 from fun _ => rfl,one_mul,
      show ∀ i, G.K none (some i) = -G.x p i from fun _ => rfl,
      show ∀ i, G.K (some i) none = -G.x p i from fun _ => rfl,sum_add_distrib,sum_neg_distrib,
      show G.B none none = -1 by rfl,show G.K none none = 2 by rfl]
    have w := G.totalW
    unfold W BookGraph.w T Q at *
    linarith only [l,h,w]
  have hi : G.moment ≤ ∑ i, G.massK i := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases ne : i = j
    · subst j
      cases i with
      | none => norm_num [B,K]
      | some i =>
        simp only [K,B,G.loopless,G.ed,if_true]
        obtain ⟨ox,oy⟩ := G.offsetRange i
        interval_cases G.x p i <;> norm_num
    rcases G.offB i j ne with v|v <;> rw [v] <;> linarith only [G.nonnegK i j]
  rw [G.totalMass] at hi
  linarith only [hi,G.totalOffset]

private lemma highBounds {k : ℤ} (h : G.T p = -2*k) :
    -(2*k+4)*G.rows ≤ G.higher ∧ G.higher ≤ 3*(2*k+4)*G.rows := by
  let f (z : ℤ) := ∑ i, ∑ j, ∑ r, ∑ t, G.K i j * G.K j r * z * G.K i t
  have g (i) : (∑ j, G.K i j * G.massK j)*G.massK i ≤ (2*k+4)*G.massK i ^ 2 := by
    have e := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
      (G.rowBound h j).1 (G.nonnegK i j))
    rw [← sum_mul] at e
    unfold massK at *
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ ∑ j, G.K i j from G.massPos i)]
  have lo : f (-1) ≤ G.higher := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun r _ =>
      sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.entryBounds r t).1
      (mul_nonneg (G.nonnegK i j) (G.nonnegK j r))) (G.nonnegK i t)
  have hi : G.higher ≤ f 3 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun r _ =>
      sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.entryBounds r t).2
      (mul_nonneg (G.nonnegK i j) (G.nonnegK j r))) (G.nonnegK i t)
  have e := sum_le_sum (s := univ) (fun i _ => g i)
  rw [← mul_sum] at e
  have eq (z : ℤ) : f z = z * ∑ i, (∑ j, G.K i j * G.massK j)*G.massK i := by
    unfold f massK
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_sum,← sum_mul]
    ring
  rw [eq] at hi lo
  unfold rows
  constructor <;> linarith only [hi,lo,e]

private lemma lastColumn (i) : 0 ≤ G.K i none ∧ G.K i none ≤ 2 ∧
    G.B i i = 3-2*G.K i none ∧ (G.K i none = 2 → ∀ j, G.K i j ≤ 2) := by
  cases i with
  | none =>
    simp only [B,K]
    refine ⟨by decide,by decide,by decide,fun _ j => ?_⟩
    cases j with
    | none => exact le_rfl
    | some j => simp only; have := G.offsetRange j; omega
  | some i =>
    have := G.offsetRange i
    simp only [B,K,G.loopless,if_true]
    refine ⟨by omega,by omega,by omega,fun hi j => ?_⟩
    have xi : G.x p i = -2 := by omega
    cases j with
    | none => simp [xi]
    | some j =>
      by_cases ne : i = j
      · subst j; norm_num [K,G.ed,xi]
      simp only [if_neg ne,sub_zero,(G.bottomSaturation i xi).1 j ne]
      have := G.offsetRange j
      omega

-- Keep the diagonal contribution when bounding the second mixed trace.
private lemma energyLower {k : ℤ} (h : G.T p = -2*k) (A M : ℤ)
    (ma : 0 ≤ M) (le : M ≤ 2*A) :
    (4*A-M)*(∑ i, G.massK i) - 3*A*(2*k+4)*(2*k+2) - A*G.rows ≤
      A*G.energy - M*G.normK := by
  have ap : 0 ≤ A := by omega
  have pt (i j r) :
      -G.K i j*G.K i r + (if j = r then (4-2*G.K j none)*G.K i j^2 else 0)
      ≤ G.K i j*G.B j r*G.K i r := by
    by_cases ne : j = r
    · subst r; rw [if_pos rfl,(G.lastColumn j).2.2.1]; exact le_of_eq (by ring)
    rw [if_neg ne]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.entryBounds j r).1
      (G.nonnegK i j)) (G.nonnegK i r)]
  have step (i j) : (4*A-M)*G.K i j - 3*A*(G.K j none*G.K i j) ≤
      A*((4-2*G.K j none)*G.K i j^2) - M*G.K i j^2 := by
    have nn := G.nonnegK i j
    obtain ⟨l,u,_,b⟩ := G.lastColumn j
    rcases show G.K j none = 0 ∨ G.K j none = 1 ∨ G.K j none = 2 by omega with z|z|z
    · rw [z]
      linarith only [mul_le_mul_of_nonneg_left (convexInt (G.K i j)) (by omega : 0 ≤ 4*A-M)]
    · rw [z]
      linarith only [mul_le_mul_of_nonneg_left (convexInt (G.K i j)) (by omega : 0 ≤ 2*A-M),
        mul_nonneg ap nn]
    rw [z]
    have ub := b z i
    rw [G.symK j i] at ub
    linarith only [mul_nonneg (sub_nonneg.mpr le) nn,
      mul_nonneg ma (mul_nonneg (sub_nonneg.mpr ub) nn)]
  have u := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun r _ => pt i j r)))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,neg_mul,sum_neg_distrib,
    ← mul_sum,← sum_mul] at u
  have v := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => step i j))
  simp only [sum_sub_distrib,← mul_sum] at v
  have aux : ∑ i, ∑ j, G.K j none*G.K i j ≤ (2*k+4)*(2*k+2) := by
    rw [sum_comm]
    have f (j) : ∑ i, G.K j none*G.K i j ≤ (2*k+4)*G.K none j := by
      rw [← mul_sum,G.symK none j,mul_comm]
      rw [show ∑ i, G.K i j = G.massK j from sum_congr rfl fun i _ => G.symK i j]
      exact mul_le_mul_of_nonneg_right (G.rowBound h j).1 (G.nonnegK _ _)
    have g := sum_le_sum (s := univ) (fun j _ => f j)
    rw [← mul_sum,show ∑ j, G.K none j = 2*k+2 from G.topRow h] at g
    exact g
  unfold rows massK energy normK
  simp only [pow_two]
  simp only [pow_two] at v u
  linarith only [mul_le_mul_of_nonneg_left u ap,v,mul_le_mul_of_nonneg_left aux ap]

private def f (i : W') := G.K i none
private def q := G.Q p + G.T p
private lemma sumF {k : ℤ} (h : G.T p = -2*k) : ∑ i, G.f i = 2*k+2 :=
  (sum_congr rfl fun i _ => G.symK i none).trans (G.topRow h)

private lemma sqF {k : ℤ} (h : G.T p = -2*k) : ∑ i, G.f i^2 = 2*k+4+G.q := by
  simp only [f,Fintype.sum_option,K,neg_sq]
  change 2^2 + G.Q p = _
  unfold q
  omega

private lemma bottomK {i} (hi : G.f i = 2) (j) : G.K i j = G.f j ∧ G.massK i = G.massK none := by
  have eq (r) : G.K i r = G.K none r := by
    cases i with
    | none => rfl
    | some i =>
      have x : G.x p i = -2 := by change -G.x p i = 2 at hi; omega
      cases r with
      | none => exact hi
      | some r =>
        by_cases ne : i = r
        · subst r; norm_num [K,G.ed,x]
        simp only [K,if_neg ne,sub_zero,(G.bottomSaturation i x).1 r ne]
  exact ⟨(eq j).trans (G.symK none j),sum_congr rfl fun r _ => eq r⟩

private lemma commuteK (i j) :
    ∑ r, G.K i r*G.B r j = ∑ r, G.B i r*G.K r j := by
  let A := Matrix.of G.B
  have a : ((A*A)*A) i j = (A*(A*A)) i j := by rw [Matrix.mul_assoc]
  have e (i j) : (A*A) i j = (if i = j then vN+9 else 0) - 4*G.K i j := G.squareB i j
  rw [Matrix.mul_apply,Matrix.mul_apply] at a
  simp only [e,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,if_true,Matrix.of_apply,A] at a
  simp only [mul_assoc,← mul_sum,mul_left_comm _ (4 : ℤ)] at a
  linarith only [a]

private lemma kForm (i) :
    ∑ j, ∑ r, G.B i j*G.K j r*G.B i r =
      (vN+9)*G.K i i - 4*∑ j, G.K i j^2 := by
  have e : ∑ j, ∑ r, G.B i j*G.K j r*G.B i r =
      ∑ j, G.K i j * ∑ r, G.B j r * G.B r i := by
    rw [sum_comm]
    simp_rw [← sum_mul,← G.commuteK]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => by rw [G.symB i r,mul_assoc]
  rw [e]
  simp only [G.squareB,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
  rw [mul_comm (vN+9),mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [G.symK j i]; ring

-- A low vertex gives a sign vector. Its cut in K controls the
-- sum of the squares of its incident deficits.
private lemma cutBound {k : ℤ} (h : G.T p = -2*k) (i : V) (x : G.x p i = -1) :
    2*k-1+2*G.q ≤ G.w i + 2*(∑ j, G.E i j^2) := by
  let a := some i
  have sign (j) : G.B a j = -1 ∨ G.B a j = 1 := by
    by_cases ne : a = j
    · subst j; simp [a,B,G.loopless,x]
    exact G.offB _ _ ne
  have pt (j r : V) : G.B a (some j)*G.K (some j) (some r)*G.B a (some r) ≤
      G.K (some j) (some r) := by
    rcases sign (some j) with l|l <;> rcases sign (some r) with u|u <;>
      rw [l,u] <;> linarith only [G.nonnegK (some j) (some r)]
  have l := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ => pt j r))
  have b : ∑ j, G.K a j ^ 2 = 5+∑ j, G.E i j^2 := by
    have d (j) : G.K a (some j)^2 = G.E i j^2+(if i = j then 4 else 0) := by
      by_cases ne : i = j
      · subst j; norm_num [a,K,G.ed,x]
      simp [a,K,ne]
    simp only [Fintype.sum_option,d,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    simp [a,K,x]; ring
  have c : ∑ j, G.B a (some j)*G.K (some j) none = -2*G.S p i + G.T p + 2 := by
    have d (j) : G.B a (some j) * G.K (some j) none =
        -2*(G.A i j*G.x p j)+G.x p j+(if i = j then 2 else 0) := by
      by_cases ne : i = j
      · subst j; norm_num [a,B,K,x,G.loopless]
      simp only [a,B,K,if_neg ne]; ring
    simp only [d,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,S,T]
  have e := G.kForm a
  rw [b,show G.K a a = 2 by norm_num [a,K,x,G.ed]] at e
  have t := G.totalMass
  simp only [massK,Fintype.sum_option,sum_add_distrib,G.symK none,show G.B a none = 1 by rfl,
    mul_one,one_mul,mul_comm (G.K (some _) none) (G.B a (some _)),c] at e t
  have w := G.rowW i
  rw [x] at w
  have f : ∑ i, G.K (some i) none = -G.T p := by simp [K,T]
  unfold q
  linarith only [l,e,t,w,h,f]

private lemma lowWeight {k : ℤ} (h : G.T p = -2*k) (hk : 10 ≤ k)
    (i : V) (x : G.x p i = -1) : 3 ≤ G.w i := by
  have a : ∑ j, G.E i j ^ 2 ≤ G.w i ^ 2 := by
    rw [pow_two]
    have r := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_right (show G.E i j ≤ G.w i from
        single_le_sum (f := G.E i) (fun v _ => G.E_nonneg i v) (mem_univ j)) (G.E_nonneg i j))
    simp only [← mul_sum,← pow_two] at r
    exact r
  have b := G.cutBound h i x
  have nn : 0 ≤ G.q := G.totalOffset
  have := G.w_nonneg i
  nlinarith

private lemma emptyNeighbour {k : ℤ} (h : G.T p = -2*k) (hk : 10 ≤ k)
    (hm : m = 20) (i : V) (x : G.x p i = -1) :
    ∃ c, i ≠ c ∧ G.A i c = 0 ∧ G.x p c = 0 ∧ G.w c = 0 := by
  by_contra! no
  have u := sum_le_sum (s := univ) (fun j _ =>
    show 2-2*G.A i j-(if i = j then 2 else 0)-G.x p j ≤
        G.w j+2*(G.x p j^2+G.x p j) by
      have := G.w_nonneg j
      have := G.zero_one i j
      have := G.offsetRange j
      rcases show G.x p j = -2 ∨ G.x p j = -1 ∨ G.x p j = 0 by omega with a|a|a
      · rw [a]; split <;> omega
      · have := G.lowWeight h hk j a
        rw [a]; split <;> omega
      have z := G.rowW j
      rw [a,h] at z
      rw [a]
      by_cases ne : i = j
      · subst j; omega
      have := no j ne
      rw [if_neg ne]
      omega)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,sum_ite_eq,mem_univ,if_true] at u
  change ↑(4*m+11)*2 - 2*G.deg i - 2 - G.T p ≤ G.W + 2*(G.Q p + G.T p) at u
  rw [G.dx,x,G.totalW] at u
  have := G.totalOffset
  omega

private lemma lowMass {k : ℤ} (h : G.T p = -2*k) (hk : 10 ≤ k) (size : 12 ≤ k ∨ m = 20)
    (i) (hi : G.f i = 1) : 8 ≤ G.massK i := by
  cases i with
  | none => change (2 : ℤ) = 1 at hi; omega
  | some i =>
    have xi : G.x p i = -1 := by change -G.x p i = 1 at hi; omega
    have e : G.massK (some i) = G.w i+3 := by
      simp [massK,Fintype.sum_option,K,xi,BookGraph.w,sum_sub_distrib]; ring
    have w := G.rowW i
    rw [xi,h] at w
    have b := G.cutBound h i xi
    have nn : 0 ≤ G.q := G.totalOffset
    by_contra! lt
    have u : G.w i = 3 := by have := G.lowWeight h hk i xi; omega
    have a (j) : G.E i j ≤ 3 := (single_le_sum (f := G.E i) (fun v _ => G.E_nonneg i v)
      (mem_univ j)).trans_eq u
    have r := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_right (a j) (G.E_nonneg i j))
    simp only [← mul_sum,← pow_two] at r
    change ∑ j, G.E i j^2 ≤ 3*G.w i at r
    obtain ⟨c,ne,na,xc,wc⟩ := G.emptyNeighbour h hk (size.resolve_left (by omega)) i xi
    have vanish (j) : G.K j (some c) = 0 := by
      rw [G.symK]
      cases j with
      | none => simp [K,xc]
      | some j =>
        have v := single_le_sum (f := G.E c) (fun v _ => G.E_nonneg c v) (mem_univ j)
        change _ ≤ G.w c at v
        have := G.E_nonneg c j
        simp [K,xc,show G.E c j = 0 by omega]
    have comm := G.commuteK (some i) (some c)
    have val (j) : G.K (some i) (some j)*G.B (some j) (some c) =
        G.E i j*G.B (some j) (some c) - (if i = j then 2 else 0) := by
      by_cases ij : i = j
      · subst j; norm_num [B,K,G.ed,xi,ne,na]
      simp only [K,if_neg ij,sub_zero]
    simp only [vanish,mul_zero,sum_const_zero,Fintype.sum_option,val,sum_sub_distrib,
      sum_ite_eq,mem_univ,if_true,show G.K (some i) none = 1 by simp [K,xi],
      show G.B none (some c) = 1 by rfl] at comm
    have ub (j) : G.E i j ≤ 2 := by
      by_contra! bad
      have hit : G.E i j = 3 := by have := a j; omega
      have z (t) (nt : t ≠ j) : G.E i t = 0 := by
        have y := sum_le_sum_of_subset_of_nonneg (f := G.E i)
          (subset_univ ({t,j} : Finset V)) (fun v _ _ => G.E_nonneg i v)
        rw [sum_pair nt] at y
        change _ ≤ G.w i at y
        have := G.E_nonneg i t
        omega
      rw [sum_eq_single j (fun t _ nt => by rw [z t nt,zero_mul]) (by simp),hit] at comm
      omega
    have d := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_right (ub j) (G.E_nonneg i j))
    simp only [← mul_sum,← pow_two] at d
    change ∑ j, G.E i j^2 ≤ 2*G.w i at d
    omega

-- The quadratic form of B² on a nonnegative vector.
private lemma normIdentity (v : W' → ℤ) :
    ∑ i, (∑ j, G.B i j*v j)^2 =
      (vN+9)*(∑ j, v j^2) - 4*∑ i, v i*(∑ j, G.K i j*v j) := by
  let u (i) := ∑ j, G.B i j*v j
  have dot (i) : ∑ j, G.B i j*u j = (vN+9)*v i - 4*∑ j, G.K i j*v j := by
    simp only [u,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,G.squareB,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,
      mem_univ,if_true]
  have e : ∑ i, v i * (∑ j, G.B i j*u j) = ∑ i, u i^2 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_two]
    conv_lhs => arg 2; ext i; rw [G.symB i j]
    simp_rw [← mul_assoc,mul_comm (v _) (G.B j _),← sum_mul]
    rfl
  change ∑ i, u i^2 = _
  rw [← e,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [dot]; ring

private lemma firstColumn (i) : ∑ j, G.B i j*G.f j = G.massK i - 2*G.f i := by
  unfold massK f
  rw [← G.commuteK]
  have eq (j) : G.K i j*G.B j none = G.K i j - (if none = j then 2*G.K i j else 0) := by
    cases j <;> simp only [B,if_true,reduceCtorEq,if_false] <;> ring
  simp only [eq,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]

private lemma columnMoment {k : ℤ} (h : G.T p = -2*k) :
    G.rows = (vN+5)*(2*k+4+G.q) +
      4*∑ i, G.f i*(G.massK i - ∑ j, G.K i j*G.f j) := by
  have a := G.normIdentity G.f
  simp only [G.firstColumn,sub_sq,mul_pow,show ∀ i, 2*G.massK i*(2*G.f i) = 4*(G.massK i*G.f i) by intro i; ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum,
    G.sqF h] at a
  simp only [rows,mul_sub,sum_sub_distrib,mul_comm (G.f _) (G.massK _)]
  linarith only [a]

private lemma massMoment {k : ℤ} (h : G.T p = -2*k) :
    (vN+1-2*G.q)*(2*k+4+G.q) ≤ G.rows := by
  have pair (i j) : 2*(G.K i j*G.f j) ≤ 2*G.K i j + G.f i*(G.f j^2-G.f j) := by
    have d : 0 ≤ G.f j ∧ G.f j ≤ 2 := ⟨(G.lastColumn j).1,(G.lastColumn j).2.1⟩
    rcases show G.f j = 0 ∨ G.f j = 1 ∨ G.f j = 2 by omega with a|a|a
    · rw [a]; linarith only [G.nonnegK i j]
    · rw [a]; linarith
    rw [G.symK i j,(G.bottomK a i).1,a]; ring_nf; exact le_rfl
  have row (i) : 2*(∑ j, G.K i j*G.f j) ≤ 2*G.massK i + G.f i*(2+G.q) := by
    have l := sum_le_sum (s := univ) (fun j _ => pair i j)
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,G.sqF h,G.sumF h] at l
    unfold massK
    linarith only [l]
  have b := sum_le_sum (s := univ) (fun i _ =>
    show -(2+G.q)*G.f i^2 ≤ 2*(G.f i*(G.massK i - ∑ j, G.K i j*G.f j)) by
      linarith only [mul_le_mul_of_nonneg_left (row i) (show 0 ≤ G.f i from G.nonnegK i none)])
  rw [← mul_sum,G.sqF h,← mul_sum] at b
  linarith only [b,G.columnMoment h]

private lemma lowNorm {k : ℤ} (h : G.T p = -2*k) (a : W') (ha : G.f a = 1) :
    (vN+9-4*(2*k+4))*(∑ j, G.K a j ^ 2) ≤ G.rows := by
  have sign (j) : G.B a j = -1 ∨ G.B a j = 1 := by
    by_cases ne : a = j
    · subst j; rw [(G.lastColumn a).2.2.1,show G.K a none = 1 from ha]; omega
    exact G.offB _ _ ne
  have u (i) : (∑ j, G.B i j * G.K a j)^2 ≤ G.massK i^2 := by
    simp_rw [G.symK a]
    rw [← G.commuteK]
    have b := abs_sum_le_sum_abs (fun j => G.K i j * G.B j a) univ
    have e (j) : |G.K i j * G.B j a| = G.K i j := by
      rw [abs_mul,abs_of_nonneg (G.nonnegK i j),G.symB j a]
      rcases sign j with l|l <;> rw [l] <;> norm_num
    simp only [e] at b
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) b 2
  have b := sum_le_sum (s := univ) (fun i _ => u i)
  rw [G.normIdentity (G.K a)] at b
  have bound := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    show 2*(G.K a i*(G.K i j*G.K a j)) ≤ G.K i j*G.K a i^2 + G.K j i*G.K a j^2 by
      rw [G.symK j i]; linarith only [mul_nonneg (G.nonnegK i j) (sq_nonneg (G.K a i-G.K a j))]))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at bound
  have c := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (G.rowBound h i).1 (sq_nonneg (G.K a i)))
  rw [← mul_sum] at c
  rw [sum_comm (f := fun i j => G.K j i*G.K a j^2)] at bound
  simp only [← sum_mul] at bound
  unfold massK at c
  unfold rows
  linarith only [b,c,bound]

private lemma cleanRow {k : ℤ} (h : G.T p = -2*k) (kp : 1 ≤ k) :
    ∃ c : V, (G.x p c = 0 ∧ G.w c = 0) ∧ (∀ j, G.K j (some c) = 0) := by
  obtain ⟨c,hc⟩ : ∃ c, G.w c < 2+G.x p c := by
    by_contra! no
    have d := sum_le_sum (s := univ) (fun j _ => no j)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at d
    change _ + G.T p ≤ G.W at d
    rw [G.totalW] at d
    have := G.totalOffset
    omega
  have xc : G.x p c = 0 ∧ G.w c = 0 := by
    have r := G.rowW c
    have := G.w_nonneg c
    have := G.offsetRange c
    rcases show G.x p c = -2 ∨ G.x p c = -1 ∨ G.x p c = 0 by omega with a|a|a <;>
      rw [a] at r <;> omega
  have zero (j) : G.K j (some c) = 0 := by
    rw [G.symK]
    cases j with
    | none => simp [K,xc.1]
    | some j =>
      have y := single_le_sum (f := G.E c) (fun v _ => G.E_nonneg c v) (mem_univ j)
      change _ ≤ G.w c at y
      have := G.E_nonneg c j
      simp [K,xc.1,show G.E c j = 0 by omega]
  exact ⟨c,xc,zero⟩

private lemma halfRow {k : ℤ} (h : G.T p = -2*k) (kp : 1 ≤ k) (i j) :
    2*G.K i j ≤ G.massK i := by
  obtain ⟨c,_,zero⟩ := G.cleanRow h kp
  let u := G.B (some c)
  have bd (r) : -G.K i r ≤ G.K i r*u r ∧ G.K i r*u r ≤ G.K i r := by
    by_cases e : some c = r
    · subst r; rw [zero]; omega
    rcases G.offB (some c) r e with a|a <;> unfold u <;> rw [a] <;> have := G.nonnegK i r <;> omega
  have z : ∑ r, G.K i r*u r = 0 := by
    unfold u
    simp_rw [G.symB (some c)]
    rw [G.commuteK]
    simp [zero]
  have up := single_le_sum (f := fun r => G.K i r+G.K i r*u r)
    (fun r _ => by have := bd r; omega) (mem_univ j)
  have q := single_le_sum (f := fun r => G.K i r-G.K i r*u r)
    (fun r _ => by have := bd r; omega) (mem_univ j)
  rw [sum_add_distrib,z] at up
  rw [sum_sub_distrib,z] at q
  unfold massK
  by_cases e : some c = j
  · subst j; rw [zero] at up ⊢; omega
  rcases G.offB (some c) j e with a|a <;> unfold u at up q <;> rw [a] at up q <;> omega

private lemma sharpEnergy {k : ℤ} (h : G.T p = -2*k) (kp : 1 ≤ k) :
    2*G.normK ≤ G.rows ∧ -G.rows ≤ G.energy ∧ G.energy ≤ 2*G.rows := by
  have norm : 2*G.normK ≤ G.rows := by
    unfold normK rows
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_right (G.halfRow h kp i j) (G.nonnegK i j))
    simp only [mul_assoc,← mul_sum,← pow_two] at a
    unfold massK at *
    exact a.trans_eq (by ring)
  have pt (i j r) : -(G.K i j*G.K i r) ≤ G.K i j*G.B j r*G.K i r ∧
      G.K i j*G.B j r*G.K i r ≤ G.K i j*G.K i r+(if j = r then 2*G.K i j^2 else 0) := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.entryBounds j r).1
        (G.nonnegK i j)) (G.nonnegK i r)]
    by_cases ne : j = r
    · subst r; rw [if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_right (G.entryBounds j j).2 (sq_nonneg (G.K i j))]
    rw [if_neg ne]
    rcases G.offB j r ne with a|a <;> rw [a] <;>
      linarith only [mul_nonneg (G.nonnegK i j) (G.nonnegK i r)]
  have l := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun r _ => (pt i j r).1
  have u := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun r _ => (pt i j r).2
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_neg_distrib,← mul_sum,← sum_mul] at l u
  refine ⟨norm,?_⟩
  simp only [energy,normK,rows,massK,pow_two] at norm ⊢
  simp only [pow_two] at u
  constructor <;> linarith only [l,u,norm]

-- The rows at vertices of degree 2m+2 agree with the first row.
private lemma columnUpper {k : ℤ} (h : G.T p = -2*k) :
    G.rows ≤ (vN+5)*(2*k+4+G.q) + 4*((2*k+4)*(2*k-G.q)-(2+G.q)^2) := by
  have pt (i) : G.f i*(G.massK i - ∑ j, G.K i j*G.f j) ≤
      (2*k+4)*(2*G.f i-G.f i^2) - (2+G.q)*(G.f i^2-G.f i) := by
    have d : 0 ≤ G.f i ∧ G.f i ≤ 2 := ⟨(G.lastColumn i).1,(G.lastColumn i).2.1⟩
    rcases show G.f i = 0 ∨ G.f i = 1 ∨ G.f i = 2 by omega with a|a|a
    · rw [a]; simp
    · have nn : 0 ≤ ∑ j, G.K i j*G.f j :=
        sum_nonneg fun j _ => mul_nonneg (G.nonnegK _ _) (G.nonnegK _ _)
      rw [a]; linarith only [nn,(G.rowBound h i).1]
    have b : ∑ j, G.K i j*G.f j = 2*k+4+G.q := by
      simp only [(fun j => (G.bottomK a j).1),← pow_two,G.sqF h]
    rw [a,b,(G.bottomK a i).2,G.topRow h]
    exact le_of_eq (by ring)
  have v := sum_le_sum (s := univ) fun i _ => pt i
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,
    ← mul_sum,G.sqF h,G.sumF h] at v
  linarith only [v,G.columnMoment h]

private lemma lossOneClean (h : G.T p = -2*1) :
    ∃ c : V, (∀ j, G.K j (some c) = 0) ∧ (∀ j : V, G.x p j = -1 → G.B (some j) (some c) = -1) := by
  obtain ⟨c,xc,zero⟩ := G.cleanRow h (by decide)
  refine ⟨c,zero,?_⟩
  have eq := G.rowW c
  rw [xc.1,xc.2] at eq
  have s : G.S p c = 0 := by omega
  intro j xj
  have u := single_le_sum (f := fun i => -(G.A c i * G.x p i)) (fun i _ =>
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (G.a0 c i) (G.offsetNonpositive i))) (mem_univ j)
  rw [sum_neg_distrib] at u
  change _ ≤ -G.S p c at u
  rw [xj,s] at u
  have := G.a0 c j
  simp [B,G.symm j c,show G.A c j = 0 by omega,show j ≠ c by rintro rfl; omega]

-- If the deficit of a low vertex is concentrated on a single edge,
-- the cut determined by its row of B exceeds the available mass.
private lemma singleEdge (h : G.T p = -2*1) (i : V) (x : G.x p i = -1) (w : G.w i = 1) :
    False := by
  obtain ⟨t,ht⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, G.E i j ≠ 0 by change G.w i ≠ 0; omega)
  have et : G.E i t = 1 := by
    have y := single_le_sum (f := G.E i) (fun v _ => G.E_nonneg i v) (mem_univ t)
    change _ ≤ G.w i at y
    have := G.E_nonneg i t
    omega
  have ne : i ≠ t := by rintro rfl; rw [G.ed] at et; omega
  have er (j) : G.E i j = if t = j then 1 else 0 := by
    by_cases jt : t = j
    · subst j; simpa using et
    have a := sum_le_sum_of_subset_of_nonneg (f := G.E i)
      (subset_univ ({t,j} : Finset V)) (fun v _ _ => G.E_nonneg i v)
    rw [sum_pair jt] at a
    change _ ≤ G.w i at a
    have := G.E_nonneg i j
    rw [if_neg jt]; omega
  let a := some i
  let b := some t
  let u := G.B a
  have e (j) : G.K a j = (if none = j then 1 else 0) +
      (if a = j then 2 else 0) + (if b = j then 1 else 0) := by
    cases j with
    | none => simp [a,b,K,x]
    | some j => simp [a,b,K,x,er]; split_ifs <;> norm_num
  have form (j) : ∑ r, G.K a r*G.B r j = G.B none j+2*G.B a j+G.B b j := by
    simp [e,add_mul,ite_mul,sum_add_distrib]
  obtain ⟨c,zc,sc⟩ := G.lossOneClean h
  have xt : G.x p t = 0 := by
    have f := G.commuteK a (some c)
    rw [form,show G.B a (some c) = -1 from sc i x,show G.B none (some c) = 1 by rfl] at f
    simp only [zc,mul_zero,sum_const_zero] at f
    have z := G.offsetRange t
    have nb : G.x p t ≠ -2 := by
      intro low
      have s := sum_le_sum_of_subset_of_nonneg (f := fun j => -G.x p j)
        (subset_univ ({i,t} : Finset V)) (fun j _ _ => neg_nonneg.mpr (G.offsetNonpositive j))
      rw [sum_pair ne,sum_neg_distrib] at s
      change _ ≤ -G.T p at s
      omega
    by_contra bad
    have y : G.B b (some c) = -1 := sc t (by omega)
    omega
  have sg (j) : u j = -1 ∨ u j = 1 := by
    by_cases r : a = j
    · subst j; simp [u,a,B,G.loopless,x]
    exact G.offB a j r
  let dot (j) := ∑ r, G.K j r*u r
  have v (j) : dot j = G.B none j+2*u j+G.B b j := by
    rw [← form,G.commuteK]
    exact sum_congr rfl fun r _ => by rw [G.symK r j,mul_comm]
  have una : u none = 1 := rfl
  have ua : u a = 1 := by simp [u,a,B,G.loopless,x]
  have bt : G.B b b = 3 := by simp [b,B,G.loopless,xt]
  have fb : G.f b = 0 := by simp [f,b,K,xt]
  have bound : dot b ≤ G.massK b := by
    refine sum_le_sum fun j _ => ?_
    rcases sg j with l|l <;> rw [l] <;> linarith only [G.nonnegK b j]
  have ub : u b = -1 := by
    have r := (G.rowBound h b).2.2
    change G.massK b ≤ _ + 2*G.f b at r
    have y := v b
    rw [bt,show G.B none b = 1 by rfl] at y
    rcases sg b with l|l <;> omega
  have bd : 4 ≤ G.massK b - u b*dot b := by
    have y := v b
    rw [bt,ub,show G.B none b = 1 by rfl] at y
    rw [ub]; omega
  have base (j) : G.f j - u j*G.f j ≤ G.massK j-u j*dot j := by
    have y := single_le_sum (f := fun r => G.K j r-u j*(G.K j r*u r))
      (fun r _ => by rcases sg j with l|l <;> rcases sg r with z|z <;>
        rw [l,z] <;> linarith only [G.nonnegK j r]) (mem_univ none)
    rw [sum_sub_distrib,← mul_sum,una,mul_one] at y
    exact y
  have cost (j) : G.f j-u j*G.f j + (if none = j then 2 else 0) +
      (if a = j then 2 else 0) + (if b = j then 4 else 0) ≤ G.massK j-u j*dot j := by
    have ab : a ≠ b := by simp [a,b,ne]
    by_cases j0 : none = j
    · subst j
      simp only [una,G.topRow h,v,show G.B none none = -1 by rfl,show G.B b none = 1 by rfl,
        show a ≠ none by simp [a],show b ≠ none by simp [b],if_false,if_true]
      omega
    rw [if_neg j0]
    by_cases ja : a = j
    · subst j
      have ma : G.massK a = 4 := by simp [massK,e,sum_add_distrib]
      rw [ua,ma,v,ua,G.symB b a,show G.B a b = -1 from ub,show G.B none a = 1 by rfl,
        if_pos rfl,if_neg ab.symm]; omega
    rw [if_neg ja]
    by_cases jb : b = j
    · subst j; rw [if_pos rfl,fb]; omega
    rw [if_neg jb]; simpa using base j
  have total := sum_le_sum (s := univ) (fun j _ => cost j)
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,G.sumF h,G.totalMass] at total
  have cross : ∑ j, u j * G.f j = 2 := by
    change ∑ j, G.B a j * G.f j = _
    rw [G.firstColumn]
    rw [show G.massK a = 4 by simp [massK,e,sum_add_distrib]]
    simp [f,a,K,x]
  have sq : ∑ j, u j*dot j = (vN+9)*2 - 4*6 := by
    have n : ∑ j, G.K a j^2 = 6 := by
      have y (j) : G.K a j^2 = (if none = j then 1 else 0) +
          (if a = j then 4 else 0) + (if b = j then 1 else 0) := by
        have ab : a ≠ b := by simp [a,b,ne]
        have an : a ≠ none := by simp [a]
        have bn : b ≠ none := by simp [b]
        rw [e]; split_ifs <;> norm_num <;> grind
      simp [y,sum_add_distrib]
    have l := G.kForm a
    rw [n,show G.K a a = 2 by simp [a,K,G.ed,x]] at l
    simpa only [u,dot,mul_sum,← mul_assoc] using l
  have := G.totalOffset
  omega

/-- A total loss of two can only occur at one vertex of degree 2m+2. -/
theorem gap5_single_loss (hm : 29 ≤ m) (h : G.T p = -2) :
    ∃ i, G.deg i = 2*(m : ℤ)+2 ∧ ∀ j, j ≠ i → G.deg j = p := by
  have hh : G.T p = -2*1 := by omega
  by_cases bottom : ∃ i, G.x p i = -2
  · obtain ⟨i,xi⟩ := bottom
    refine ⟨i,by unfold x at xi; omega,?_⟩
    intro j ne
    have s := sum_le_sum_of_subset_of_nonneg (f := fun j => -G.x p j)
      (subset_univ ({j,i} : Finset V)) (fun j _ _ => neg_nonneg.mpr (G.offsetNonpositive j))
    rw [sum_pair ne,sum_neg_distrib] at s
    change _ ≤ -G.T p at s
    have := G.offsetNonpositive j
    rw [G.dx]
    omega
  have d (i) : G.x p i = 0 ∨ G.x p i = -1 := by
    have := G.offsetRange i
    have e : G.x p i ≠ -2 := fun a => bottom ⟨i,a⟩
    omega
  have qz : G.q = 0 := by
    unfold q Q T
    rw [← sum_add_distrib]
    exact sum_eq_zero fun j _ => by rcases d j with a|a <;> rw [a] <;> norm_num
  have ct := G.columnMoment hh
  have r := sum_le_sum (s := univ) (fun i _ =>
    show G.f i*(G.massK i - ∑ j, G.K i j*G.f j) ≤ 6*G.f i by
      have u : 0 ≤ ∑ j, G.K i j*G.f j :=
        sum_nonneg fun j _ => mul_nonneg (G.nonnegK _ _) (G.nonnegK _ _)
      have := (G.rowBound hh i).1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by omega) (G.nonnegK _ _))
  rw [← mul_sum,G.sumF hh] at r
  rw [qz] at ct
  obtain ⟨i,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, G.x p j ≠ 0 from by change G.T p ≠ 0; omega)
  have xi : G.x p i = -1 := (d i).resolve_left hi.2
  have norm := G.lowNorm hh (some i) (by simp [f,K,xi])
  have y (j) : G.K (some i) (some j)^2 = G.E i j^2+(if i = j then 4 else 0) := by
    by_cases e : i = j
    · subst j; norm_num [K,G.ed,xi]
    simp [K,e]
  have e := sum_le_sum (s := univ) (fun j _ => convexInt (G.E i j))
  change G.w i ≤ _ at e
  simp only [Fintype.sum_option,y,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    show G.K (some i) none = 1 by simp [K,xi]] at norm
  have small : G.w i < 3 := by
    by_contra! a
    nlinarith only [r,ct,norm,hm,mul_nonneg (show 0 ≤ vN+9-4*(2*1+4) by omega)
      (show 0 ≤ (∑ j, G.E i j^2)-3 by omega)]
  have w := G.rowW i
  rw [xi,h] at w
  have := G.w_nonneg i
  exact False.elim (G.singleEdge hh i xi (by omega))

private lemma heavyLow {k : ℤ} (h : G.T p = -2*k) (hm : m = 44) (hk : 15 ≤ k)
    (hu : k ≤ 16) (a : W') (ha : G.f a = 1) : 10 ≤ G.massK a := by
  have v := G.lowMass h (by omega) (by omega) a ha
  have ev : G.massK a ≠ 9 := by
    cases a with
    | none => change (2 : ℤ) = 1 at ha; omega
    | some i =>
      have x : G.x p i = -1 := by change -G.x p i = 1 at ha; omega
      have e : G.massK (some i) = G.w i+3 := by
        simp [massK,Fintype.sum_option,K,x,BookGraph.w,sum_sub_distrib]; ring
      have w := G.rowW i
      rw [x,h] at w
      omega
  by_contra! contra
  have ma : G.massK a = 8 := by omega
  have da : G.K a a = 2 := by
    cases a with
    | none => rfl
    | some i =>
      have x : G.x p i = -1 := by change -G.x p i = 1 at ha; omega
      norm_num [K,G.ed,x]
  have sg (j) : G.B a j = -1 ∨ G.B a j = 1 := by
    by_cases ne : a = j
    · subst j; rw [(G.lastColumn a).2.2.1,show G.K a none = 1 from ha]; omega
    exact G.offB _ _ ne
  have c := single_le_sum (f := fun j => 4*G.K a j-G.K a j^2 -
      (if a = j then 4 else 0)) (fun j _ => by
    by_cases ne : a = j
    · subst j; rw [da,if_pos rfl]; decide
    rw [if_neg ne]
    have := G.halfRow h (by omega) a j
    nlinarith only [mul_nonneg (G.nonnegK a j) (show 0 ≤ 4-G.K a j by omega)]) (mem_univ none)
  have an : a ≠ none := by intro e; subst a; change (2 : ℤ) = 1 at ha; omega
  rw [show G.K a none = 1 from ha,if_neg an,sum_sub_distrib,sum_sub_distrib,
    ← mul_sum,show ∑ j, G.K a j = 8 from ma,sum_ite_eq,if_pos (mem_univ _)] at c
  let d (j) := ∑ r, G.B a j*G.K j r*G.B a r
  have pt (j) : G.massK j^2 ≤ 8*G.massK j +
      (2*k+4)*(G.massK j - d j + 2*G.K a j - (if a = j then 4 else 0)) := by
    have up : d j ≤ G.massK j := by
      refine sum_le_sum fun r _ => ?_
      rcases sg j with l|l <;> rcases sg r with t|t <;> rw [l,t] <;> linarith only [G.nonnegK j r]
    have nn := G.nonnegK a j
    have mx := (G.rowBound h j).1
    by_cases ne : a = j
    · subst j; rw [da,if_pos rfl,ma]; rw [ma] at up
      nlinarith only [mul_nonneg (by omega : 0 ≤ 2*k+4) (by omega : 0 ≤ 8-d a)]
    rw [if_neg ne]
    have eq : d j = ∑ r, G.K a r*G.B r j*G.B a j := by
      rw [← sum_mul,G.commuteK,sum_mul]
      exact sum_congr rfl fun r _ => by rw [G.symK r j]; ring
    have bd (r) : G.K a r*G.B r j*G.B a j ≤ G.K a r+(if r = j then 2*G.K a j else 0) := by
      by_cases rj : r = j
      · subst r; rw [if_pos rfl]
        have := G.entryBounds j j
        rcases sg j with l|l <;> rw [l] <;>
          nlinarith only [nn,mul_le_mul_of_nonneg_left this.2 nn,mul_le_mul_of_nonneg_left this.1 nn]
      rw [if_neg rj]
      rcases sg j with l|l <;> rcases G.offB r j rj with t|t <;> rw [l,t] <;>
        linarith only [G.nonnegK a r]
    have y := sum_le_sum (s := univ) (fun r _ => bd r)
    rw [← eq,sum_add_distrib,show ∑ j, G.K a j = 8 from ma,sum_ite_eq',if_pos (mem_univ _)] at y
    linarith only [mul_nonneg (G.massPos j) (show 0 ≤ 8+2*G.K a j-d j by omega),
      mul_nonneg (sub_nonneg.mpr mx) (show 0 ≤ G.massK j-d j+2*G.K a j by omega)]
  have l := sum_le_sum (s := univ) (fun j _ => pt j)
  have z : ∑ j, d j = (vN+9)*2 - 4*∑ j, G.K a j^2 := by rw [← da]; exact G.kForm a
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,show ∑ j, G.K a j = 8 from ma,sum_ite_eq,if_pos (mem_univ _),z,G.totalMass] at l
  have lo := G.massMoment h
  have qn := G.totalOffset
  have qq : G.q ≤ 2*k := by
    have u := sum_le_sum (s := univ) (fun j _ =>
      show G.f j^2 ≤ 2*G.f j by
        have r := G.lastColumn j
        unfold f; nlinarith only [mul_nonneg r.1 (sub_nonneg.mpr r.2.1)])
    rw [← mul_sum,G.sumF h,G.sqF h] at u; omega
  unfold rows q at *
  subst m
  interval_cases k <;> norm_num at lo l qq c qn <;>
    nlinarith only [lo,l,qn,qq,c,mul_le_mul_of_nonneg_right qq qn]

private lemma largeLoss {k : ℤ} (h : G.T p = -2*k) (hk : 10 ≤ k) (D : ℤ)
    (hd : D = 8 ∨ D = 10) (short : D = 10 → k ≤ 16) (lowRows : ∀ i, G.f i = 1 → D ≤ G.massK i) :
    (2*k+4)*(vN+1) ≤ (2*k+4+D)*(2*vN+2) - D*(2*k+4)*(2*k+1) := by
  have caps (i) : D*G.f i ≤ G.massK i ∧
      G.massK i^2 ≤ (2*k+4+D)*G.massK i - D*(2*k+4)*G.f i +
        (D/2)*(2*k+4)*(G.f i^2-G.f i) := by
    have r := G.rowBound h i
    have d : 0 ≤ G.f i ∧ G.f i ≤ 2 := ⟨(G.lastColumn i).1,(G.lastColumn i).2.1⟩
    have u := G.massPos i
    rcases show G.f i = 0 ∨ G.f i = 1 ∨ G.f i = 2 by omega with a|a|a
    · rw [a]
      constructor
      · omega
      rcases hd with rfl|rfl <;> norm_num <;> nlinarith only [mul_nonneg u (sub_nonneg.mpr r.1),u]
    · have low := lowRows i a
      rw [a]
      constructor
      · omega
      nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr r.1)]
    rw [a,(G.bottomK a i).2,G.topRow h]
    rcases hd with rfl|rfl <;> norm_num <;> constructor <;> nlinarith only [hk]
  have x := sum_le_sum (s := univ) (fun i _ => (caps i).1)
  have y := sum_le_sum (s := univ) (fun i _ => (caps i).2)
  rw [← mul_sum,G.sumF h,G.totalMass] at x
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,G.sqF h,
    G.sumF h,G.totalMass] at y
  have nn : 0 ≤ G.q := G.totalOffset
  have lo := G.massMoment h
  unfold q rows at *
  have pos := mul_nonneg nn (show 0 ≤ vN+1-2*(2*k+4+G.Q p+G.T p) by
    rcases hd with rfl|rfl <;> omega)
  rcases hd with rfl|rfl <;> norm_num at lo y
  · linarith only [lo,y,nn,pos]
  linarith only [lo,y,nn,pos,mul_nonneg nn (show 0 ≤ 40-(2*k+4) by omega)]

private lemma signature {s k : ℤ} (h : G.T p = -2*k) (hs : 0 ≤ s)
    (L₁ L₂ A₁ A₂ A₃ : ℤ)
    (mode : L₁ = 16 ∧ L₂ = 529 ∧ A₁ = 620 ∧ A₂ = 2200 ∧ A₃ = 45 ∨
      L₁ = 9 ∧ L₂ = 625 ∧ A₁ = 700 ∧ A₂ = 2700 ∧ A₃ = 140)
    (sq : vN+9 = s^2) (lo : L₁*s^2 ≤ 25*(s^2-4*(2*k+4)))
    (hi : 400*(s^2+4*(2*k+2)) ≤ L₂*s^2) :
    ∃ n : ℤ, let e := s^3*(2*n)-s^2*(3*vN-4*k-1)-2*G.moment;
      -(A₃*s^3)*G.normK ≤ 100*s^4*e-A₁*s^2*G.energy-A₂*G.higher ∧
      100*s^4*e-A₁*s^2*G.energy-A₂*G.higher ≤ A₃*s^3*G.normK := by
  have even : Even (Fintype.card W') := by
    rw [Fintype.card_option,Fintype.card_fin]; exact ⟨2*m+6,by omega⟩
  apply intSpectrum G.B G.K s hs G.symB G.symK (by rw [← sq]; exact G.squareB) G.nonnegK
    L₁ L₂ A₁ A₂ A₃ mode _
    even _ _ _ _ _ (by rw [G.traceB,h]; ring) rfl rfl rfl rfl
  intro i
  obtain ⟨a,b,_⟩ := G.rowBound h i
  unfold massK at a b
  omega

private lemma intermediateLoss {k s : ℤ} (h : G.T p = -2*k)
    (sizes : m = 20 ∧ s = 10 ∧ k = 6 ∨ m = 31 ∧ s = 12 ∧ 8 ≤ k ∧ k ≤ 9 ∨
      m = 44 ∧ s = 14 ∧ 10 ≤ k ∧ k ≤ 12) : False := by
  have data : 0 ≤ s ∧ vN+9 = s^2 ∧ 9*s^2 ≤ 25*(s^2-4*(2*k+4)) ∧
      400*(s^2+4*(2*k+2)) ≤ 625*s^2 := by
    rcases sizes with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩ <;> norm_num <;> omega
  obtain ⟨ps,sq,lo,hi⟩ := data
  obtain ⟨n,e⟩ := G.signature h ps 9 625 700 2700 140 (by decide) sq lo hi
  dsimp only at e
  have r : 16*G.rows ≤ 16*((vN+5)*(2*k+4)+4*(2*k+4)*(2*k)-16) +
      (vN+5-4*(2*k+4)-16)^2 := by
    linarith only [G.columnUpper h,sq_nonneg (8*G.q-(vN+5-4*(2*k+4)-16))]
  have b := G.sharpEnergy h (by omega)
  have f := G.highBounds h
  have a := G.momentBounds h
  clear h
  rcases sizes with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,p1,p2⟩|⟨rfl,rfl,p1,p2⟩
  · rcases (show n ≤ 12 ∨ 13 ≤ n by omega) with j|j
    all_goals
      norm_num at e r b f a
      linarith only [e,r,b,f,a,j]
  · rcases (show n ≤ 15 ∨ 16 ≤ n by omega) with j|j
    all_goals interval_cases k <;> norm_num at e r b f a <;>
      linarith only [e,r,b,f,a,j]
  rcases (show n ≤ 18 ∨ 19 ≤ n by omega) with j|j
  all_goals interval_cases k <;> norm_num at e r b f a <;>
    linarith only [e,r,b,f,a,j]

private lemma smallLoss {k s : ℤ} (h : G.T p = -2*k)
    (sizes : m = 20 ∧ s = 10 ∧ 1 ≤ k ∧ k ≤ 2 ∨
      m = 31 ∧ s = 12 ∧ 1 ≤ k ∧ k ≤ 4 ∨ m = 44 ∧ s = 14 ∧ 2 ≤ k ∧ k ≤ 6) : False := by
  have data : 0 ≤ s ∧ vN+9 = s^2 ∧ 16*s^2 ≤ 25*(s^2-4*(2*k+4)) ∧
      400*(s^2+4*(2*k+2)) ≤ 529*s^2 ∧ 0 ≤ 45*s^3 ∧ 45*s^3 ≤ 2*(620*s^2) := by
    rcases sizes with ⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩ <;> norm_num <;> omega
  obtain ⟨ps,sq,lo,hi,nn,mx⟩ := data
  obtain ⟨n,e⟩ := G.signature h ps 16 529 620 2200 45 (by decide) sq lo hi
  dsimp only at e
  have r := G.rowSquares h
  have tm : ∑ i, G.massK i ≤ 2*vN+2 := by rw [G.totalMass]; have := G.totalOffset; omega
  have l := G.energyLower h _ _ nn mx
  have b := G.sharpEnergy h (by omega)
  have f := G.highBounds h
  have a := G.momentBounds h
  clear h
  rcases sizes with ⟨rfl,rfl,p1,p2⟩|⟨rfl,rfl,p1,p2⟩|⟨rfl,rfl,p1,p2⟩
  · rcases (show n ≤ 13 ∨ 14 ≤ n by omega) with j|j
    all_goals interval_cases k <;> norm_num at e r tm l b f a <;>
      linarith only [e,r,tm,l,b,f,a,j]
  · rcases (show n ≤ 16 ∨ 17 ≤ n by omega) with j|j
    all_goals interval_cases k <;> norm_num at e r tm l b f a <;>
      linarith only [e,r,tm,l,b,f,a,j]
  rcases (show n ≤ 19 ∨ 20 ≤ n by omega) with j|j
  all_goals interval_cases k <;> norm_num at e r tm l b f a <;>
    linarith only [e,r,tm,l,b,f,a,j]

/-- The total loss of degree is even. Small positive losses are excluded by
the signed multiplicity of the bordered matrix. -/
theorem gap5_square_degree_loss (size : m = 20 ∨ m = 31 ∨ m = 44) :
    ∃ k : ℤ, G.T p = -2*k ∧ 4*k ≤ vN ∧
      (m = 20 → 3 ≤ k ∧ k ≤ 9 ∧ k ≠ 6) ∧
      (m = 31 → 5 ≤ k ∧ k ≤ 12 ∧ (k ≤ 7 ∨ 10 ≤ k)) ∧
      (m = 44 → k = 1 ∨ 7 ≤ k ∧ k ≤ 14 ∧ (k ≤ 9 ∨ 13 ≤ k)) := by
  obtain ⟨d,hd⟩ := even_sym G.A G.symm G.loopless
  let k := vN*(m+2) - d
  have h : G.T p = -2*k := by
    simp only [T,x,deg,sum_sub_distrib,hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold k; push_cast; ring
  have cap : 4*k ≤ vN := by
    have w : 0 ≤ G.W := sum_nonneg fun i _ => G.w_nonneg i
    have := G.totalOffset
    rw [G.totalW] at w
    omega
  have kp : 1 ≤ k := by
    by_contra! e
    apply G.gap5_regular_square_exclusion size
    intro i
    have b := single_le_sum (f := fun j => -G.x p j)
      (fun j _ => neg_nonneg.mpr (G.offsetNonpositive j)) (mem_univ i)
    rw [sum_neg_distrib] at b
    change _ ≤ -G.T p at b
    have := G.offsetNonpositive i
    unfold x at b this
    omega
  refine ⟨k,h,cap,?_,?_,?_⟩
  · intro hm; constructor
    · by_contra! lt; exact G.smallLoss (s := 10) h (by omega)
    refine ⟨?_,by by_contra! t; exact G.intermediateLoss (s := 10) h (by omega)⟩
    by_contra! lt
    have a := G.largeLoss h (by omega) 8 (by decide) (by omega) (G.lowMass h (by omega) (by omega))
    rw [hm] at a
    norm_num at a
    nlinarith only [a,lt,show 10 ≤ k by omega]
  · intro hm; constructor
    · by_contra! lt; exact G.smallLoss (s := 12) h (by omega)
    refine ⟨?_,by by_contra! t; exact G.intermediateLoss (s := 12) h (by omega)⟩
    by_contra! lt
    have a := G.largeLoss h (by omega) 8 (by decide) (by omega) (G.lowMass h (by omega) (by omega))
    rw [hm] at a
    norm_num at a
    nlinarith only [a,lt,show 13 ≤ k by omega]
  intro hm
  by_cases t : k = 1
  · exact Or.inl t
  right; constructor
  · by_contra! lt; exact G.smallLoss (s := 14) h (by omega)
  refine ⟨?_,by by_contra! t; exact G.intermediateLoss (s := 14) h (by omega)⟩
  by_contra! lt
  have cap16 : k ≤ 16 := by
    by_contra! high
    have a := G.largeLoss h (by omega) 8 (by decide) (by omega) (G.lowMass h (by omega) (by omega))
    rw [hm] at a
    norm_num at a
    nlinarith only [a,high,show 17 ≤ k by omega]
  have z := G.largeLoss h (by omega) 10 (by decide) (by omega) (G.heavyLow h hm (by omega) cap16)
  rw [hm] at z
  interval_cases k <;> norm_num at z

end UniversalCompass.BookGraph

#print axioms UniversalCompass.BookGraph.SignedSpectrum.gap5_weighted_trace
#print axioms UniversalCompass.BookGraph.gap5_regular_cyclotomic
#print axioms UniversalCompass.BookGraph.gap5_regular_uniform
#print axioms UniversalCompass.BookGraph.gap5_regular_square_exclusion
#print axioms UniversalCompass.BookGraph.gap5_single_loss
#print axioms UniversalCompass.BookGraph.gap5_square_degree_loss
