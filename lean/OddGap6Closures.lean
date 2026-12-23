import Gap6ClosureOddV2
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Deficit cycles in odd book graphs

On a closed set of rows of mass two the deficit operator is the sum of
the two steps along a cycle, allowing a double edge. Reduction at a prime
splitting the cyclotomic polynomial pairs the signs of the bordered
eigenvalues, except at one order for each of the three square scales.
Averages of walks of length one or nine preserve the exceptional mode.
-/

open Finset
namespace UniversalCompass.BookGraph.OddCycles
noncomputable section
open Polynomial
open scoped IntermediateField
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && upto f n

private lemma checked {f : ℕ → Bool} {n i : ℕ} (h : upto f n = true) (lo : 0 < i)
    (hi : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl|a
    · exact h.1
    exact ih h.2 (by omega)

-- The triple gives a prime, a primitive root and a quadratic nonresidue.
private def valid (s q : ℕ) (v : ℕ × ℕ × ℕ) : Bool :=
  let (p,z,d) := v
  decide (2 < p ∧ p < 1600 ∧ 2*((p-1)/2) = p-1) &&
    upto (fun i => decide (i = 1 ∨ p ≤ i ∨ p % i ≠ 0)) 40 &&
    decide (z^q % p = 1) &&
    upto (fun i => decide (z^i % p ≠ 1)) (q-1) &&
    decide ((d+4*(z+z^(q-1))) % p = s % p) &&
    decide (d^((p-1)/2) % p ≠ 1 ∧ d^((p-1)/2) % p ≠ 0)

private lemma specialize {s q : ℕ} (hq : 0 < q) (v : ℕ × ℕ × ℕ)
    (ok : valid s q v = true) {z : ℂ} (hz : IsPrimitiveRoot z q)
    (P : ℤ[X]) (e : (aeval z P)^2 + 4*(z+z⁻¹) = (s : ℂ)) : False := by
  obtain ⟨p,a,d⟩ := v
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hp,b,t⟩,pr⟩,u⟩,lt⟩,r⟩,n1,n0⟩ := ok
  have hp' : Nat.Prime p := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro i hi le
    have ub : i ≤ 40 := by
      have := Nat.le_sqrt.mp le
      nlinarith
    have ip : i < p := by have := Nat.le_sqrt.mp le; nlinarith
    have a1 := of_decide_eq_true (checked pr (by omega : 0 < i) ub)
    exact fun dvd => (by omega : p % i ≠ 0) (Nat.mod_eq_zero_of_dvd dvd)
  let : Fact p.Prime := ⟨hp'⟩
  have root : IsPrimitiveRoot (a : ZMod p) q := by
    apply IsPrimitiveRoot.mk_of_lt _ hq
    · rw [← Nat.cast_pow,← ZMod.natCast_mod, u,Nat.cast_one]
    intro i hi il ea
    have ne := of_decide_eq_true (checked lt hi (by omega))
    rw [← Nat.cast_pow,← Nat.cast_one, ZMod.natCast_eq_natCast_iff,Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at ea
    exact ne ea
  let R : ℤ[X] := P^2 + 4*(X+X^(q-1)) - (s : ℤ[X])
  have inv : z^(q-1) = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hq,hz.pow_eq_one]
  have zero : aeval z R = 0 := by simp [R,inv,map_ofNat,e]
  have dvd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hq) zero
  rw [← cyclotomic_eq_minpoly hz hq] at dvd
  have van : aeval (a : ZMod p) (cyclotomic q ℤ) = 0 := by
    simpa [aeval_def,eval₂_eq_eval_map,IsRoot.def] using root.isRoot_cyclotomic hq
  have ev : aeval (a : ZMod p) R = 0 := by
    obtain ⟨Q,hQ⟩ := dvd
    rw [hQ,map_mul,van,zero_mul]
  have res : (d : ZMod p)+4*((a : ZMod p)+(a : ZMod p)^(q-1)) = (s : ZMod p) := by
    exact_mod_cast (show ((↑(d+4*(a+a^(q-1))) : ZMod p)) = ↑s from
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr r)
  simp only [R,map_sub,map_add,map_pow,map_mul,map_ofNat,aeval_X,map_natCast] at ev
  have sq : (d : ZMod p) = (aeval (a : ZMod p) P)^2 := by linear_combination res - ev
  have f := ZMod.pow_card_sub_one (aeval (a : ZMod p) P)
  rw [← t,pow_mul,← sq,← Nat.cast_pow] at f
  split at f
  · rw [← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff,Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at f
    exact n1 f
  rw [← Nat.cast_zero,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.zero_mod] at f
  exact n0 f

private def residues57 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(3,2,2),(7,2,5),(5,2,2),(11,4,7),
  (19,8,15),(29,24,14),(41,3,30),(19,4,2),(11,8,8),(23,4,17),
  (13,2,8),(53,24,5),(29,4,11),(31,9,24),(17,10,3),(103,61,24),
  (19,13,12),(191,52,84),(41,39,26),(43,25,5),(23,17,5),(47,14,41),
  (73,30,5),(101,16,18),(53,11,3),(109,97,69),(29,2,18),(59,4,40),
  (31,3,23),(311,260,194),(97,28,28),(67,16,43),(103,39,62),(71,58,11),
  (37,15,14),(149,63,58),(191,37,167),(79,9,3),(41,11,35),(83,16,55),
  (43,28,37),(173,83,171),(89,9,70),(181,14,130),(47,31,39),(283,163,188),
  (97,53,92),(197,59,58),(101,4,40),(103,25,31),(53,8,51),(107,16,73),
  (109,31,70),(331,67,115),(113,51,90),(229,183,32),(59,2,47),(709,149,327),
  (61,35,11),(367,47,314),(311,142,238),(127,9,77),(193,125,102),(131,4,40),
  (67,7,38),(269,16,60),(137,9,51),(139,4,40),(71,7,69),(569,302,507),
  (73,5,7),(293,16,66),(149,4,40),(151,36,131),(229,2,47),(463,380,350),
  (79,3,70),(317,16,72),(241,85,26),(163,84,78),(83,2,47),(167,25,37),
  (337,227,62),(1021,491,397),(173,64,28),(349,273,159),(89,3,14),(179,4,40),
  (181,4,40),(547,131,485),(277,125,60),(373,261,172),(283,27,148),(191,170,123),
  (97,21,19),(389,16,90),(197,39,108),(199,9,109),(101,8,75),(607,311,593),
  (103,51,67),(619,382,117),(313,61,285),(211,4,40),(107,8,78),(643,214,499),
  (109,96,59),(1091,353,691),(331,27,145),(223,9,194),(113,3,6),(227,16,163),
  (229,148,22),(461,16,108),(233,9,150)]

private def residues65 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(5,1,2),(5,4,3),(7,2,6),(17,13,14),(31,16,24),
  (7,3,5),(29,16,8),(17,15,7),(19,4,10),(31,29,13),(23,8,21),
  (37,8,14),(53,16,14),(29,4,19),(31,20,22),(17,3,12),(103,34,44),
  (0,0,0),(191,136,167),(41,36,12),(43,9,19),(23,10,20),(47,21,39),
  (73,52,31),(101,16,26),(53,4,48),(109,97,77),(29,2,26),(59,5,56),
  (31,17,15),(311,260,202),(97,77,87),(67,4,48),(103,39,70),(71,2,55),
  (37,2,18),(149,16,38),(191,37,175),(79,4,48),(41,6,13),(83,64,32),
  (43,28,2),(173,16,44),(89,42,41),(181,75,28),(47,40,13),(283,281,75),
  (97,94,46),(197,16,50),(101,4,48),(103,25,39),(53,2,2),(107,64,43),
  (109,36,42),(331,239,174),(113,63,21),(229,151,13),(59,2,55),(709,222,282),
  (61,2,55),(367,7,351),(311,142,246),(127,9,85),(193,164,68),(131,64,30),
  (67,61,45),(269,16,68),(137,2,55),(139,4,48),(71,59,66),(569,302,515),
  (73,5,15),(293,16,74),(149,4,48),(151,88,63),(229,216,223),(463,266,202),
  (79,3,78),(317,16,80),(241,102,35),(163,4,48),(83,2,55),(167,25,45),
  (337,227,70),(1021,125,782),(173,4,48),(349,256,28),(89,27,3),(179,64,111),
  (181,94,24),(547,131,493),(277,125,68),(373,256,329),(283,27,156),(191,170,131),
  (97,5,83),(389,16,98),(197,4,48),(199,193,156),(101,2,55),(607,122,582),
  (103,5,3),(619,400,192),(313,61,293),(211,4,48),(107,2,55),(643,96,190),
  (109,24,96),(1091,1024,789),(331,65,29),(223,94,97),(113,21,40),(227,29,215),
  (229,12,93),(461,16,116),(233,9,158)]

private def residues73 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(3,1,2),(0,0,0),(31,25,15),(5,2,3),(11,5,6),
  (7,3,6),(29,7,3),(17,9,12),(19,4,18),(11,2,8),(23,2,17),
  (13,2,11),(53,16,22),(29,4,27),(31,20,30),(17,3,3),(103,72,31),
  (19,14,14),(191,30,42),(41,21,22),(43,9,27),(23,5,20),(47,25,33),
  (73,52,39),(101,16,34),(53,4,3),(109,97,85),(29,8,26),(59,4,56),
  (31,17,23),(311,113,287),(97,46,7),(67,55,32),(103,39,78),(71,2,63),
  (37,32,5),(149,73,32),(191,166,28),(79,2,63),(41,29,12),(83,4,56),
  (43,12,39),(173,117,87),(89,9,86),(181,16,54),(47,13,46),(283,66,212),
  (97,48,83),(197,16,58),(101,49,48),(103,25,47),(53,8,14),(107,64,51),
  (109,36,50),(331,215,12),(113,9,24),(229,151,21),(59,8,11),(709,564,477),
  (61,2,2),(367,47,330),(311,206,185),(127,9,93),(193,87,20),(131,4,56),
  (67,2,63),(269,16,76),(137,9,67),(139,4,56),(71,7,14),(569,302,523),
  (73,45,60),(293,256,134),(149,4,56),(151,36,147),(229,216,2),(463,266,210),
  (79,3,7),(317,16,88),(241,102,43),(163,46,59),(83,8,82),(167,25,53),
  (337,255,212),(1021,125,790),(173,64,44),(349,16,96),(89,3,30),(179,16,143),
  (181,94,32),(547,267,310),(277,269,244),(373,16,102),(283,241,12),(191,170,139),
  (97,40,39),(389,35,333),(197,4,56),(199,193,164),(101,2,63),(607,308,189),
  (103,5,11),(619,382,133),(313,56,229),(211,16,167),(107,2,63),(643,611,603),
  (109,39,79),(1091,235,1055),(331,178,261),(223,177,5),(113,17,38),(227,4,56),
  (229,36,107),(461,16,124),(233,9,166)]


private def scan (s e : ℕ) (v : List (ℕ × ℕ × ℕ)) :=
  upto (fun q => q == e || valid s q (v[q]?.getD (0,0,0))) 116

private lemma residues (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73) :
    ∃ v, scan s (if s = 57 then 1 else if s = 65 then 18 else 2) v = true := by
  rcases size with rfl|rfl|rfl
  · exact ⟨residues57, by decide +kernel⟩
  · exact ⟨residues65, by decide +kernel⟩
  · exact ⟨residues73, by decide +kernel⟩

private def triple {R : Type} [Ring R] (x : R) := x^3 - 3*x

private def shift (s : ℕ) (u : ℝ) :=
  if s = 57 then u else if s = 65 then -triple (triple u) else -u

-- A square root in the cyclotomic field belongs to its ring of integers.
private lemma integralGen {q : ℕ} (hq : 0 < q) (z : ℂ) (hz : IsPrimitiveRoot z q)
    (y : ℂ) (hy : y ∈ ℚ⟮(z+z⁻¹)⟯) (iy : IsIntegral ℤ y) :
    y ∈ Algebra.adjoin ℤ ({z} : Set ℂ) := by
  let K := ℚ⟮z⟯
  let a := IntermediateField.AdjoinSimple.gen ℚ z
  have inc : ℚ⟮(z+z⁻¹)⟯ ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr (K.add_mem a.2 (K.inv_mem a.2))
  let b : K := ⟨y,inc hy⟩
  have ib : IsIntegral ℤ b := IsIntegral.tower_bot ((algebraMap K ℂ).injective) iy
  have : NeZero q := ⟨hq.ne'⟩
  have : IsCyclotomicExtension {q} ℚ K := by
    change IsCyclotomicExtension {q} ℚ (IntermediateField.adjoin ℚ {z}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      ((hz.isIntegral hq).tower_top (A := ℚ)).isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension ℚ
  have ha : IsPrimitiveRoot a q := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  obtain ⟨v,hv⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton ha).isIntegral_iff.mp ib
  have f : b ∈ Algebra.adjoin ℤ ({a} : Set K) := hv ▸ v.2
  have g : (algebraMap K ℂ b) ∈ (Algebra.adjoin ℤ ({a} : Set K)).map
      (IsScalarTower.toAlgHom ℤ K ℂ) := ⟨b,f,rfl⟩
  rw [AlgHom.map_adjoin_singleton] at g
  exact g

private lemma exceptional {s q : ℕ} (size : s = 57 ∨ s = 65 ∨ s = 73)
    (hq : 0 < q) (le : q ≤ 116) {z : ℂ} (hz : IsPrimitiveRoot z q)
    (x u : ℝ) (e : (u : ℂ) = z+z⁻¹) (link : x^2 = (s : ℝ)-4*u) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ shift s u = 2 := by
  let D := ℚ⟮z+z⁻¹⟯
  let F := D.toSubfield.comap Complex.ofRealHom
  have sq : x^2 ∈ F := by
    change ((x^2 : ℝ) : ℂ) ∈ D
    rw [link]; push_cast; rw [e]
    exact D.sub_mem (D.natCast_mem s) (D.mul_mem (by norm_num)
      (IntermediateField.mem_adjoin_simple_self ℚ _))
  by_cases hx : x ∈ F
  · have eq : (x : ℂ)^2 = (s : ℂ) - 4*(z+z⁻¹) := by rw [← e]; exact_mod_cast link
    have ix : IsIntegral ℤ (x : ℂ) := IsIntegral.of_pow (n := 2) (by decide)
      (by rw [eq]; exact (isIntegral_natCast _).sub ((show IsIntegral ℤ (4 : ℂ) by exact_mod_cast (show IsIntegral ℤ ((4 : ℕ) : ℂ) from isIntegral_natCast _)).mul
        ((hz.isIntegral hq).add (hz.inv.isIntegral hq))))
    have mem := integralGen hq z hz (x : ℂ) hx ix
    rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
    obtain ⟨P,hP⟩ := mem
    change aeval z P = (x : ℂ) at hP
    obtain ⟨v,hv⟩ := residues s size
    have ok := checked hv hq le
    simp only [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with r|r
    · right
      rcases size with rfl|rfl|rfl <;> norm_num [shift] at r ⊢ <;> subst q
      · have a := hz.pow_eq_one
        rw [pow_one] at a
        have b : (u : ℂ) = 2 := by rw [e,a]; norm_num
        exact_mod_cast b
      · have a : z^9 = -1 := (sq_eq_one_iff.mp
          (show (z^9)^2 = 1 by rw [← pow_mul]; exact hz.pow_eq_one)).resolve_left
            (fun h => (by decide : ¬18 ∣ 9) (hz.dvd_of_pow_eq_one _ h))
        have t (w : ℂ) (hw : w ≠ 0) : triple (w+w⁻¹) = w^3+(w^3)⁻¹ := by
          unfold triple; field_simp; ring
        have b : triple (triple (u : ℂ)) = -2 := by
          rw [e,t z (hz.ne_zero (by decide)),t _ (pow_ne_zero 3 (hz.ne_zero (by decide))),
            ← pow_mul,show 3*3 = 9 by decide,a]; norm_num
        unfold triple at b ⊢
        have a2 : triple (triple u) = -2 := by unfold triple; exact_mod_cast b
        unfold triple at a2
        linarith
      have a : z = -1 := (sq_eq_one_iff.mp hz.pow_eq_one).resolve_left
        (fun h => (by decide : ¬2 ∣ 1) (hz.dvd_of_pow_eq_one _ (by rw [pow_one,h])))
      have b : (u : ℂ) = -2 := by rw [e,a]; norm_num
      have a2 : u = -2 := by exact_mod_cast b
      linarith
    exact (specialize hq _ r hz P (by rw [hP,eq]; ring)).elim
  exact Or.inl ⟨F,sq,hx⟩

section Multiplicity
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

private lemma reciprocal {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (t : F) :
    ∃ z w : F, z+w = t ∧ z*w = 1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < 2)
  exact ⟨(t+r)/2,(t-r)/2,by ring,by linear_combination -hr/4⟩

-- Traversing either of the two incidences multiplies the corresponding
-- complex amplitude by z. There are at most twice as many amplitudes as vertices.
private lemma orderBound (K : ι → ι → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 58) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (vec : ∀ i, ∑ j, (K i j : ℂ)*v j = (z+z⁻¹)*v i) :
    ∃ q, 0 < q ∧ q ≤ (116) ∧ IsPrimitiveRoot z q := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ (116) ∧ z^d = 1 by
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
  have card : D.card < (range (116+1)).card := by
    have h := card_union_le (univ.image fun i => f i (a i)) (univ.image fun i => f i (b i))
    have l := h.trans (add_le_add card_image_le card_image_le)
    rw [card_range]
    exact lt_of_le_of_lt l (by rw [card_univ]; omega)
  obtain ⟨j,hj,r,hr,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (hu : u ∈ range (116+1)) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ (116) ∧ z^d = 1 := by
    rw [mem_range] at hu
    exact ⟨u-l,by omega,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases ne.lt_or_gt with h|h
  · exact rep j r hr h e
  exact rep r j hj h e.symm

omit [DecidableEq ι] in
private lemma weightedSum (l : ι → ℝ) (w : ℝ → ℝ)
    (rule : ∀ j, #{i | l j = l i} = #{i | -l j = l i} ∨ w (l j ^ 2) = 0) :
    ∑ i, w (l i ^ 2)*l i = 0 := by
  let f (x : ℝ) := w (x ^ 2)*x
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
    have neg : f (-l j) = -f (l j) := by simp [f]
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

private def stepValue (x : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => x
  | n+2 => x*stepValue x (n+1)-stepValue x n

variable {α : Type} [Fintype α] [DecidableEq α]

-- Extend paths in both directions. The choice of endpoints is independent
-- of the column of the orthogonal matrix.
omit [Fintype ι] [DecidableEq ι] in
private lemma walks (K : α → α → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2) (diag : ∀ i, K i i = 0)
    (U : α → ι → ℝ) (u : ι → ℝ)
    (vec : ∀ i j, ∑ r, (K i r : ℝ)*U r j = u j*U i j) (i : α) :
    (∃ a b, a ≠ i ∧ b ≠ i ∧ ∀ j, u j * U i j = U a j + U b j) ∧
    ∃ a b, ∀ j, triple (triple (u j)) * U i j = U a j + U b j := by
  choose a b ab using fun i => rowTwo (K i) (nn i) (row i)
  have edges (x y) : 0 < K x y ↔ a x = y ∨ b x = y := by
    by_cases h : a x = y <;> by_cases k : b x = y <;> norm_num [ab,h,k]
  have val (x j) : u j*U x j = U (a x) j + U (b x) j := by
    simpa [ab,add_mul,ite_mul,sum_add_distrib] using (vec x j).symm
  have next (x y) (h : 0 < K x y) :
      ∃ z, 0 < K y z ∧ ∀ j, u j * U y j = U x j + U z j := by
    rw [ks] at h
    rcases (edges y x).mp h with rfl|rfl
    · exact ⟨_,(edges _ _).mpr (.inr rfl),val _⟩
    exact ⟨_,(edges _ _).mpr (.inl rfl),fun j => (val y j).trans (add_comm _ _)⟩
  have ne := mt (edges i i).mpr (by rw [diag]; omega)
  refine ⟨⟨a i,b i,fun e => ne (.inl e),fun e => ne (.inr e),val _⟩,?_⟩
  have walk (n : ℕ) : ∃ x y z w, 0 < K x z ∧ 0 < K y w ∧
      (∀ j, stepValue (u j) n * U i j = U x j + U y j) ∧
      (∀ j, stepValue (u j) (n+1) * U i j = U z j + U w j) := by
    induction n with
    | zero =>
      exact ⟨i,i,a i,b i,(edges _ _).mpr (.inl rfl),(edges _ _).mpr (.inr rfl),
        fun j => by rw [stepValue,two_mul],fun j => by rw [stepValue,val]⟩
    | succ n ih =>
      obtain ⟨x,y,z,w,xz,yw,r,t⟩ := ih
      obtain ⟨p,hp,e⟩ := next x z xz
      obtain ⟨q,hq,f⟩ := next y w yw
      refine ⟨z,w,p,q,hp,hq,t,fun j => ?_⟩
      rw [stepValue,sub_mul,mul_assoc,t,r,mul_add,e,f]
      ring
  obtain ⟨_,_,c,d,_,_,_,t⟩ := walk 8
  have nine (x : ℝ) : triple (triple x) = stepValue x 9 := by
    simp only [triple,stepValue]; ring
  exact ⟨c,d,fun j => by rw [nine]; exact t j⟩

omit [DecidableEq α] in
private lemma step_bound (U : α → ℝ) (u : ℝ) (nz : ∃ i, U i ≠ 0)
    (eq : ∀ i, ∃ a b, u*U i = U a+U b) : |u| ≤ 2 := by
  obtain ⟨j,hj⟩ := nz
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |U i|) ⟨j,mem_univ j⟩
  have pos := (abs_pos.mpr hj).trans_le (hi j (mem_univ j))
  obtain ⟨a,b,e⟩ := eq i
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_mul,e,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hi a (mem_univ a)) (hi b (mem_univ b)))

private lemma modes (K : α → α → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card α ≤ 58) (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73)
    (x u : ℝ) (link : x^2 = (s : ℝ) - 4*u)
    (v : α → ℝ) (nz : ∃ i, v i ≠ 0) (vec : ∀ i, ∑ j, (K i j : ℝ)*v j = u*v i) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ shift s u = 2 := by
  obtain ⟨z,w,e,t⟩ := reciprocal (u : ℂ)
  have ne := left_ne_zero_of_mul_eq_one t
  rw [show w = z⁻¹ from eq_inv_of_mul_eq_one_right t] at e
  have vc (i) : ∑ j, (K i j : ℂ)*(v j : ℂ) = (z+z⁻¹)*(v i : ℂ) := by
    rw [e]; exact_mod_cast vec i
  obtain ⟨a,ha⟩ := nz
  obtain ⟨q,hq,le,hz⟩ := orderBound K ks nn row bound (fun i => v i) ⟨a,by exact_mod_cast ha⟩ z ne vc
  exact exceptional size hq le hz x u e.symm link

-- A symmetric contraction whose trace pairing with the original matrix
-- preserves its trace. On the cycle block it averages two signed steps.
private lemma contraction (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (C : Finset ι) (K : C → C → ℤ)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (row : ∀ i, ∑ j, K i j = 2) (diag : ∀ i, K i i = 0)
    (bound : C.card ≤ 58) (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73)
    (sq : ∀ (i : C) j, (A*A) i j = (if i.val = j then (s : ℤ) else 0) -
      4*(∑ a : C, if a.val = j then K i a else 0)) :
    ∃ P : ι → ι → ℝ, (∀ i j, P i j = P j i) ∧ (∀ i, ∑ j, P i j ^ 2 ≤ 1) ∧
      (∑ i, ∑ j, P i j * A i j) = (A.trace : ℝ) ∧
      ∀ i : C, ∃ a b : C,
        (a ≠ i ∧ b ≠ i ∧ ∀ j, 2 * P i j =
          (if a.val = j then 1 else 0) + (if b.val = j then 1 else 0)) ∨
        (∀ j, 2 * P i j =
          -((if a.val = j then 1 else 0) + (if b.val = j then 1 else 0))) := by
  classical
  let B := A.map (Int.castRingHom ℝ)
  let l := h.eigenvalues
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  let k := fun j => ((s : ℝ)-l j^2)/4
  let V := fun (i : C) j => U i j
  have col (i j) : ∑ r, U r i*U r j = if i = j then 1 else 0 := by
    have e : star U * U = 1 := Unitary.coe_star_mul_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have ort (i j) : ∑ r, U i r*U j r = if i = j then 1 else 0 := by
    have e : U * star U = 1 := Unitary.coe_mul_star_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have bu (i j) : (B*U) i j = U i j * l j := by
    have e := congrFun (h.mulVec_eigenvectorBasis j) i
    rw [mul_comm (U i j)]
    simpa [B,U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct] using e
  have ku (i : C) (j) : ∑ a, (K i a : ℝ)*V a j = k j * V i j := by
    have e : ((B*B)*U) i j = U i j * l j ^ 2 := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [bu,← mul_assoc,← sum_mul]
      change (B*U) i j * l j = _
      rw [bu]; ring
    rw [show B*B = (A*A).map (Int.castRingHom ℝ) from Matrix.map_mul.symm, Matrix.mul_apply] at e
    simp only [Matrix.map_apply,sq,Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_sum,Int.cast_ite,Int.cast_zero,sub_mul,ite_mul,zero_mul,
      sum_sub_distrib,sum_ite_eq,mem_univ,if_true,mul_assoc,← mul_sum] at e
    simp only [sum_mul,ite_mul,zero_mul] at e
    rw [sum_comm] at e
    simp only [sum_ite_eq,mem_univ,if_true] at e
    unfold V k
    linarith only [e]
  have step := walks K ks nn row diag V k ku
  let seen := fun t : ℝ => ∃ j, l j ^ 2 = t ∧ ∃ i : C, V i j ≠ 0
  let w := fun t => if seen t then shift s (((s : ℝ)-t)/4)/2 else 1
  have small (j) : |w (l j^2)| ≤ 1 := by
    by_cases v : seen (l j^2)
    · obtain ⟨r,e,nz⟩ := v
      rw [← e]
      have a : |k r| ≤ 2 := step_bound (fun i => V i r) _ nz fun i => by
        obtain ⟨a,b,_,_,t⟩ := (step i).1
        exact ⟨a,b,t r⟩
      have b : |triple (triple (k r))| ≤ 2 := step_bound (fun i => V i r) _ nz fun i => by
        obtain ⟨a,b,t⟩ := (step i).2
        exact ⟨a,b,t r⟩
      unfold w
      rw [if_pos (show seen (l r^2) from ⟨r,rfl,nz⟩),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
        div_le_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
      change |shift s (k r)| ≤ 2
      unfold shift; split_ifs <;> simp_all only [abs_neg]
    simp [w,v]
  have pair (j) : #{i | l j = l i} = #{i | -l j = l i} ∨ w (l j^2)-1 = 0 := by
    by_cases v : seen (l j^2)
    · obtain ⟨r,e,nz⟩ := v
      have eq : k r = k j := by simp [k,e]
      rcases modes K ks nn row (by simpa using bound) s size (l j) (k r)
          (by rw [eq]; unfold k; ring) (fun i => V i r) nz (fun i => ku i r) with ⟨F,u,z⟩|u
      · exact .inl (pairedCount A h F _ u z)
      right
      rw [eq] at u
      rw [show w (l j^2) = shift s (k j)/2 by
        unfold w; rw [if_pos (show seen (l j^2) from ⟨r,e,nz⟩)],u]
      norm_num
    right; simp [w,v]
  let P := fun i j => ∑ r, U i r * w (l r^2) * U j r
  refine ⟨P,fun i j => sum_congr rfl fun r _ => by ring,?_,?_,?_⟩
  · intro i
    have parseval (v : ι → ℝ) : ∑ j, (∑ r, v r * U j r)^2 = ∑ r, v r^2 := by
      simp only [pow_two,sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      simp only [mul_mul_mul_comm (v r) (U _ r),← mul_sum,col]
      simp
    rw [show ∑ j, P i j ^ 2 = ∑ r, (U i r * w (l r^2))^2 from
      parseval (fun r => U i r * w (l r^2))]
    calc
      _ ≤ ∑ r, U i r * U i r := sum_le_sum fun r _ => by
        rw [mul_pow,← pow_two]
        exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (small r))
      _ = 1 := by simp [ort]
  · have eq (i) : ∑ j, P i j * A i j = ∑ r, w (l r^2)*l r*(U i r*U i r) := by
      simp only [P,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      have t (j) : U i r * w (l r^2) * U j r * A i j =
          U i r * w (l r^2) * (B i j * U j r) := by simp [B]; ring
      simp only [t,← mul_sum]
      change U i r * w (l r^2) * (B*U) i r = _
      rw [bu]; ring
    simp only [eq]
    rw [sum_comm]
    simp only [← mul_sum,col,if_true,mul_one]
    have a := weightedSum l (fun t => w t-1) pair
    simp only [sub_mul,one_mul,sum_sub_distrib] at a
    rw [sub_eq_zero.mp a]
    simpa [Matrix.trace,l] using h.trace_eq_sum_eigenvalues.symm
  intro i
  have t (r) : 2 * (U i r * w (l r^2)) = shift s (k r)*V i r := by
    by_cases v : V i r = 0
    · change U i r = 0 at v
      simp [V,v]
    unfold w
    rw [if_pos (show seen (l r^2) from ⟨r,rfl,i,v⟩)]
    unfold V k; ring
  have form (j) : 2 * P i j = ∑ r, shift s (k r)*V i r * U j r := by
    simp only [P,mul_sum,← mul_assoc,t]
  obtain ⟨a,b,na,nb,e⟩ := (step i).1
  by_cases a57 : s = 57
  · refine ⟨a,b,.inl ⟨na,nb,fun j => ?_⟩⟩
    rw [form]
    simp only [shift,a57,if_true,e,add_mul,sum_add_distrib,V,ort]
  by_cases a65 : s = 65
  · obtain ⟨c,d,t9⟩ := (step i).2
    refine ⟨c,d,.inr fun j => ?_⟩
    rw [form]
    simp only [shift,if_neg a57,if_pos a65,neg_mul,t9,add_mul,sum_add_distrib,V,ort,sum_neg_distrib]
  refine ⟨a,b,.inr fun j => ?_⟩
  rw [form]
  simp only [shift,a57,a65,if_false,neg_mul,e,add_mul,sum_add_distrib,V,ort,sum_neg_distrib]

/-- A closed block of c cycle rows contributes at most c after averaging.
Cauchy–Schwarz bounds the remaining r rows by r times the square root of r+15. -/
theorem cycle_trace (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (entry : ∀ i j, if i = j then -2 ≤ A i j ∧ A i j ≤ 4 else A i j = -1 ∨ A i j = 1)
    (C : Finset ι) (K : C → C → ℤ) (dc : ∀ i ∈ C, 0 ≤ A i i)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (row : ∀ i, ∑ j, K i j = 2) (diag : ∀ i, K i i = 0)
    (bound : C.card ≤ 58) (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73)
    (sq : ∀ (i : C) j, (A*A) i j = (if i.val = j then (s : ℤ) else 0) -
      4*(∑ a : C, if a.val = j then K i a else 0)) :
    A.trace ≤ (C.card : ℤ) ∨ (A.trace - C.card)^2 ≤
      ((Cᶜ.card : ℤ))^2*(Cᶜ.card + 15 : ℤ) := by
  obtain ⟨P,ps,norm,tr,pt⟩ := contraction A h C K ks nn row diag bound s size sq
  let f := fun i => ∑ j, P i j * A i j
  have low (i) (hi : i ∈ C) (j) : -1 ≤ (A i j : ℝ) := by
    have e := entry i j
    split at e
    · subst j; exact_mod_cast (show -1 ≤ A i i by have := dc i hi; omega)
    exact_mod_cast (show -1 ≤ A i j by omega)
  have short (i) (hi : i ∈ C) : f i ≤ 1 := by
    obtain ⟨a,b,t⟩ := pt ⟨i,hi⟩
    have up (j : C) (ne : j ≠ ⟨i,hi⟩) : (A i j : ℝ) ≤ 1 := by
      have e := entry i j
      rw [if_neg (show i ≠ j.val from fun h => ne (Subtype.ext h.symm))] at e
      exact_mod_cast (show A i j ≤ 1 by omega)
    have eq (d : ℝ) (e : ∀ j, 2 * P i j =
        d*((if a.val = j then 1 else 0)+(if b.val = j then 1 else 0))) :
        2*f i = d*((A i a : ℝ)+A i b) := by
      simp only [f,mul_sum,← mul_assoc,e]
      simp only [mul_assoc,add_mul,ite_mul,one_mul,zero_mul,← mul_sum,
        sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    rcases t with ⟨na,nb,t⟩|t
    · linarith only [eq 1 (by simpa using t),up a na,up b nb]
    linarith only [eq (-1) (by simpa using t),low i hi a,low i hi b]
  have zero (i) (hi : i ∈ Cᶜ) (j) (hj : j ∉ Cᶜ) : P i j * A i j = 0 := by
    obtain ⟨a,b,t⟩ := pt ⟨j,by simpa using hj⟩
    have ne (x : C) : x.val ≠ i := fun e => (mem_compl.mp hi) (e ▸ x.property)
    rw [ps]
    have z : 2 * P j i = 0 := by
      rcases t with ⟨_,_,t⟩|t <;> simpa [ne a,ne b] using t i
    rw [show P j i = 0 by linarith,zero_mul]
  have long (i) (hi : i ∈ Cᶜ) : f i ≤ Real.sqrt (Cᶜ.card+15) := by
    have ub : ∑ j ∈ Cᶜ, (A i j : ℝ)^2 ≤ (Cᶜ.card : ℝ)+15 := by
      have pt (j) (_ : j ∈ Cᶜ) : (A i j : ℝ)^2 ≤ 1 + if i = j then 15 else 0 := by
        have e := entry i j
        split_ifs at *
        · obtain ⟨a,b⟩ := e
          have a' : -2 ≤ (A i j : ℝ) := by exact_mod_cast a
          have b' : (A i j : ℝ) ≤ 4 := by exact_mod_cast b
          nlinarith
        rcases e with e|e <;> norm_num [e]
      simpa [sum_add_distrib,hi] using sum_le_sum pt
    have pv : ∑ j ∈ Cᶜ, P i j ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)).trans (norm i)
    unfold f
    rw [← sum_subset (subset_univ Cᶜ) (fun j _ hj => zero i hi j hj)]
    exact Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
      ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) pv).trans ub))
  have a := sum_le_sum short
  have b := sum_le_sum long
  rw [sum_const,nsmul_eq_mul,mul_one] at a
  rw [sum_const,nsmul_eq_mul] at b
  have t := sum_add_sum_compl C f
  change (∑ i, f i) = _ at tr
  by_cases le : A.trace ≤ (C.card : ℤ)
  · exact .inl le
  right
  have pos : 0 ≤ (A.trace : ℝ)-C.card := sub_nonneg.mpr (by exact_mod_cast (le_of_not_ge le))
  have e : (A.trace : ℝ)-C.card ≤ Cᶜ.card * Real.sqrt (Cᶜ.card+15) := by linarith
  have w := pow_le_pow_left₀ pos e 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at w
  exact_mod_cast w

end
end UniversalCompass.BookGraph.OddCycles

namespace UniversalCompass.BookGraph
set_option maxHeartbeats 1200000

variable {m : ℕ}
variable (G : BookGraph (4*m + 13) m (m + 6))
local notation "V" => Fin (4*m + 13)
local notation "p" => (2*(m : ℤ) + 5)
local notation "vN" => (4*(m : ℤ) + 13)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma params :
    G.bC p = m + 4 ∧ G.aC p = 5 ∧ G.hC p = m + 1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma totalW : G.W = 3*(vN - G.Q p) := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private lemma rowW (i : V) :
    G.w i = 3 + G.T p - 3*G.x p i - G.x p i ^ 2 - 2*G.S p i := by
  rw [G.compass_row p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  ring

private lemma aw (i : V) : 2 * (∑ j, G.A i j * G.w j) =
    3*vN + 12 - vN * G.x p i - 9 * G.x p i ^ 2 - 2 * G.x p i ^ 3 +
    G.T p - 4 * G.Q p + 2 * G.U p i - (7 + 2 * G.x p i) * G.w i + 4 * G.R p i := by
  obtain ⟨hb, ha, hh, hc, hl⟩ := G.params
  rw [G.two_Aw_identity p, hb, ha, hh, hc, hl]
  ring
-- Bordering the signed adjacency matrix removes the constant term in its square.
private def B : Option V → Option V → ℤ
  | none, none => -2
  | none, some _ | some _, none => 1
  | some i, some j => 2*G.A i j - 1 + if i = j then 5+2*G.x p i else 0

private def K : Option V → Option V → ℤ
  | none, none => 3
  | none, some i | some i, none => -G.x p i
  | some i, some j => G.E i j - if i = j then G.x p i^2 + 4*G.x p i else 0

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
    ∑ k, G.B i k * G.B k j = (if i = j then vN+16 else 0) - 4*G.K i j := by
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
      let a := fun k => 5+2*G.x p k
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

theorem gap6_bordered_equations :
    (∀ i j, (G.borderedAdjacency * G.borderedAdjacency) i j =
      (if i = j then vN+16 else 0) - 4*G.borderedDeficit i j) ∧
    G.borderedAdjacency * G.borderedDeficit = G.borderedDeficit * G.borderedAdjacency := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  have b (i j) : A i j = G.B i j := by cases i <;> cases j <;> rfl
  have d (i j) : D i j = G.K i j := by cases i <;> cases j <;> rfl
  have sq (i j) : (A*A) i j = (if i = j then vN+16 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,b,d,G.squareB]
  refine ⟨sq,?_⟩
  change A * D = D * A
  ext i j
  have e := congrArg (fun M => M i j) (Matrix.mul_assoc A A A)
  change (A*A*A) i j = (A*(A*A)) i j at e
  rw [Matrix.mul_apply (M := A*A),Matrix.mul_apply (N := A*A)] at e
  simp only [sq,sub_mul,mul_sub,ite_mul,
    mul_ite,zero_mul,mul_zero,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,if_true,
    mul_assoc,mul_left_comm _ (4 : ℤ),← mul_sum] at e
  simp only [Matrix.mul_apply]
  linarith only [e]

/-- Every closed family of normal vertices of deficit two has bounded size. -/
theorem gap6_cycle_bound (size : m = 7 ∨ m = 9 ∨ m = 11)
    (C : Finset V) (normal : ∀ i ∈ C, G.x p i = 0 ∧ G.w i = 2)
    (closed : ∀ i ∈ C, ∀ j ∉ C, G.E i j = 0) :
    let t := 4*vN - 2 + 2*G.T p
    let r := vN+1-(C.card : ℤ)
    t ≤ C.card ∨ (t-C.card)^2 ≤ r^2*(r+15) := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  let F := C.image some
  have b (i j) : A i j = G.B i j := by cases i <;> cases j <;> rfl
  have d (i j) : D i j = G.K i j := by cases i <;> cases j <;> rfl
  have sval : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15 := by omega
  have ord : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have range (i : V) : -2 ≤ G.x p i ∧ G.x p i ≤ 0 :=
    ⟨G.degree_floor_nonsquare sval i,((G.gap6_odd_reduction ord).1 i).2⟩
  have herm : (A.map (Int.castRingHom ℝ)).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply,b,G.symB j i]
  have entry (i j) : if i = j then -2 ≤ A i j ∧ A i j ≤ 4 else A i j = -1 ∨ A i j = 1 := by
    rw [b]
    cases i <;> cases j <;> simp [B]
    rename_i i j
    by_cases e : i = j
    · subst j; simp [G.loopless]; have := range i; omega
    simp only [if_neg e]; have := G.zero_one i j; omega
  have mem (i) (hi : i ∈ F) : ∃ a ∈ C, some a = i := mem_image.mp hi
  have core (i : V) (hi : i ∈ C) (j : V) : D (some i) (some j) = G.E i j := by
    simp [d,K,(normal i hi).1]
  have dc (i) (hi : i ∈ F) : 0 ≤ A i i := by
    obtain ⟨a,ha,rfl⟩ := mem i hi
    simp [b,B,G.loopless,(normal a ha).1]
  have ks (i j : F) : D i j = D j i := by rw [d,d,G.symK]
  have nn (i j : F) : 0 ≤ D i j := by
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    obtain ⟨c,_,ec⟩ := mem _ j.property
    rw [← ea,← ec,core a ha]; exact G.E_nonneg _ _
  have diag (i : F) : D i i = 0 := by
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    rw [← ea,core a ha,G.ed]
  have zero (i : F) (j) (hj : j ∉ F) : D i j = 0 := by
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    rw [← ea]
    cases j with
    | none => simp [d,K,(normal a ha).1]
    | some j => rw [core a ha,closed a ha j (fun h => hj (mem_image_of_mem _ h))]
  have restrict (f : Option V → ℤ) (hf : ∀ j ∉ F, f j = 0) :
      ∑ a : F, f a = ∑ j, f j := by
    rw [← sum_subtype F (fun _ => Iff.rfl) f]
    exact sum_subset (subset_univ _) fun j _ => hf j
  have row (i : F) : ∑ j : F, D i j = 2 := by
    rw [restrict (D i) (zero i)]
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    rw [← ea,Fintype.sum_option]
    simp only [core a ha]
    rw [d,K,(normal a ha).1,neg_zero,zero_add]
    exact (normal a ha).2
  have sq (i : F) (j) : (A*A) i j = (if i.val = j then (↑(4*m+29) : ℤ) else 0) -
      4*(∑ a : F, if a.val = j then D i a else 0) := by
    rw [restrict (fun a => if a = j then D i a else 0) (by
      intro a na; simp [zero i a na]),sum_ite_eq',if_pos (mem_univ _)]
    have t := G.gap6_bordered_equations.1 i j
    change (A*A) i j = (if i.val = j then vN+16 else 0) - 4*D i j at t
    rw [t]; push_cast; ring_nf
  have card : F.card = C.card := card_image_of_injective C (Option.some_injective _)
  have ub : C.card ≤ 4*m+13 := by simpa using card_le_univ C
  have tr : A.trace = 4*vN - 2 + 2*G.T p := by
    simp only [Matrix.trace,Matrix.diag_apply,b,Fintype.sum_option,B,G.loopless,if_true,
      sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,T]
    push_cast; ring
  have t := OddCycles.cycle_trace A herm entry F (fun i j => D i j) dc ks nn row diag
    (by omega) (4*m+29) (by omega) sq
  have c : (Fᶜ.card : ℤ) = vN+1-C.card := by
    rw [card_compl,Fintype.card_option,Fintype.card_fin,card]; omega
  rw [tr,c,card] at t
  exact t

private def weight (i : V) := -G.x p i
private def countLow (i : V) := ∑ j, G.A i j * G.weight j
private def loss (i : V) := ∑ j, G.E i j * G.weight j
private def neighbours (f : V → ℤ) (i : V) := ∑ j, G.A i j * f j

private structure SplitRows (G : BookGraph (4*m+13) m (m+6)) : Prop where
  two : ∀ i, G.x p i = -1 ∨ G.x p i = 0

namespace SplitRows
variable {G : BookGraph (4*m+13) m (m+6)} (C : SplitRows G)
include C

private lemma binary (i : V) : G.weight i = 1 ∨ G.weight i = 0 := by
  unfold weight; have := C.two i; omega

private lemma rows (i : V) :
    G.deg i = p-G.weight i ∧
    G.w i = 3+G.T p+2*G.weight i+2*G.countLow i ∧
    2*G.neighbours G.w i = 3*vN+12+(vN-7)*G.weight i+5*G.T p+2*G.countLow i -
      (7-2*G.weight i)*G.w i - 4*G.loss i := by
  have sq (j : V) : G.x p j^2 = -G.x p j := by rcases C.two j with h|h <;> rw [h] <;> decide
  have us : G.U p i = -G.S p i := by simp only [U,S,sq,mul_neg,sum_neg_distrib]
  have qt : G.Q p = -G.T p := by simp only [Q,sq,sum_neg_distrib,T]
  have a : G.countLow i = -G.S p i := by simp [S,countLow,weight]
  have b : G.loss i = -G.R p i := by simp [R,loss,weight]
  rw [a,b]
  unfold weight neighbours
  have r := G.rowW i
  have w := G.aw i
  rcases C.two i with h|h <;> rw [h] at r w ⊢ <;>
    refine ⟨?_,?_,?_⟩
  all_goals first | (rw [G.dx,h]; ring) | linarith only [w,r,qt,us]

private lemma lossBounds (i : V) : 0 ≤ G.loss i ∧ G.loss i ≤ G.w i := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (G.E_nonneg i j) (by have := C.binary j; omega)
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (G.E_nonneg i j) (by have := C.binary j; omega)

private lemma total : G.W = 3*(vN+G.T p) := by
  have sq (j : V) : G.x p j^2 = -G.x p j := by rcases C.two j with h|h <;> rw [h] <;> decide
  rw [G.totalW,show G.Q p = -G.T p by simp only [Q,sq,sum_neg_distrib,T]]
  ring

omit C in
private lemma wt : ∑ j, G.weight j = -G.T p := by simp [weight,T]

omit C in
private lemma symmetric (f : V → ℤ) :
    (∑ i, G.weight i * G.neighbours f i) = ∑ i, f i * G.countLow i := by
  simp only [neighbours,countLow,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i]; ring
end SplitRows

private lemma loss_zero (i) (z : G.R p i = 0)
    (two : ∀ j, G.x p j = -1 ∨ G.x p j = 0) (j) (x : G.x p j = -1) :
    G.E i j = 0 := by
  have t : ∑ k, G.E i k * (-G.x p k) = 0 := by simp only [mul_neg,sum_neg_distrib]; exact neg_eq_zero.mpr z
  have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun k => G.E i k * (-G.x p k))
    (fun k _ => mul_nonneg (G.E_nonneg i k) (by have := two k; omega))).mp t j (mem_univ j)
  simpa [x] using e

/-- At loss three an isolated low vertex cannot coexist with an edge between
other low vertices when all normal rows are positive. -/
theorem three_isolated_forces_independent (size : m = 7 ∨ m = 9 ∨ m = 11)
    (three : G.T p = -3) (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0)
    (i : V) (x : G.x p i = -1) (w : G.w i = 2) :
    ∀ j, G.x p j = -1 → G.w j = 2 := by
  have ord : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  have lo (j) : 2 ≤ G.w j := by
    rcases C.two j with u|u
    · exact (G.gap6_odd_reduction ord).2.2.2.2.1 j u
    have := (G.gap6_odd_deficit_parity (by rcases size with h|h|h <;> rw [h] <;> decide) j).1
    have := floor j u
    have := G.w_nonneg j
    omega
  have wt : G.weight i = 1 := by simp [weight,x]
  obtain ⟨d,r,a⟩ := C.rows i
  rw [wt] at d r a
  have c : G.countLow i = 0 := by omega
  have pt (j) (_ : j ∈ univ) : 2-2*G.A i j ≤ G.w j-G.A i j*G.w j := by
    rcases G.zero_one i j with u|u <;> rw [u] <;> linarith [lo j]
  have rev : (∑ j, (G.w j-G.A i j*G.w j)) ≤ ∑ j, (2-2*G.A i j) := by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    change G.W-G.neighbours G.w i ≤ ↑(4*m+13)*2 - 2*G.deg i
    push_cast
    linarith only [C.total,a,three,d,w,c,(C.lossBounds i).2]
  intro j xj
  have e := single_le_sum (s := univ) (f := fun k => G.A i k*G.weight k)
    (fun k _ => mul_nonneg (G.a0 i k) (by have := C.binary k; omega)) (mem_univ j)
  change _ ≤ G.countLow i at e
  have z : G.A i j = 0 := by simp [weight,xj,c] at e; exact le_antisymm e (G.a0 i j)
  have f := single_le_sum (s := univ) (f := fun k => G.w k-G.A i k*G.w k-(2-2*G.A i k))
    (fun k hk => sub_nonneg.mpr (pt k hk)) (mem_univ j)
  rw [sum_sub_distrib,z] at f
  linarith only [rev,f,lo j]

/-- Every low vertex has a low neighbour if all normal rows are positive. -/
theorem three_low_nonisolated (size : m = 7 ∨ m = 9 ∨ m = 11)
    (three : G.T p = -3) (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0)
    (i : V) (x : G.x p i = -1) : 4 ≤ G.w i := by
  have ord : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  by_contra! h
  have lo := (G.gap6_odd_reduction ord).2.2.2.2.1 i x
  have := (G.gap6_odd_deficit_parity (by rcases size with a|a|a <;> rw [a] <;> decide) i).1
  have two := G.three_isolated_forces_independent size three floor i x (by omega)
  obtain ⟨rows,loss,sep⟩ := G.three_low_partition ord three floor two
  let D := univ.filter fun j => G.x p j = 0 ∧ G.w j = 2
  have mem (j) : j ∈ D ↔ G.x p j = 0 ∧ G.w j = 2 := by simp [D]
  have closed (j) (hj : j ∈ D) (k) (hk : k ∉ D) : G.E j k = 0 := by
    obtain ⟨xj,wj⟩ := (mem j).mp hj
    rcases C.two k with u|u
    · exact G.loss_zero j (by rw [loss,xj,mul_zero]) C.two k u
    rw [G.E_symm]
    exact sep k ((rows k).resolve_left (fun w => hk ((mem k).mpr ⟨u,w⟩))) j wj
  have pt (j) (_ : j ∈ univ) : (if j ∈ D then (4 : ℤ) else 0) =
      6-G.w j+4*G.x p j := by
    simp only [mem]
    have := C.two j
    have := rows j
    have := two j
    split <;> omega
  have sum := sum_congr (s₁ := univ) rfl pt
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,← mul_sum] at sum
  change _ = _ - G.W + 4*G.T p at sum
  have card : (D.card : ℤ) = 3*m+9 := by rw [C.total,three] at sum; omega
  have b := G.gap6_cycle_bound size D (fun j hj => (mem j).mp hj) closed
  dsimp only at b
  rw [card,three] at b
  rcases size with rfl|rfl|rfl <;> norm_num at b

theorem forty_nine_seven_exclusion (hm : m = 9) (seven : G.T p = -7)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) : False := by
  have C : SplitRows G := ⟨(G.two_degrees_of_positive_rows (by omega) floor).1⟩
  have rows := (G.seven_low_rows (.inl hm) seven floor).2 hm
  let D := univ.filter fun j => G.x p j = 0
  have mem (j) : j ∈ D ↔ G.x p j = 0 := by simp [D]
  have closed (i) (hi : i ∈ D) (j) (hj : j ∉ D) : G.E i j = 0 :=
    G.loss_zero i (by rw [(rows i).2,(mem i).mp hi,mul_zero]) C.two j
      ((C.two j).resolve_right (mt (mem j).mpr hj))
  have card : D.card = 42 := by
    have a (i) (_ : i ∈ univ) : (if i ∈ D then (1 : ℤ) else 0) = 1+G.x p i := by
      simp only [mem]; rcases C.two i with e|e <;> norm_num [e]
    have t := sum_congr (s₁ := univ) rfl a
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    unfold T at seven
    omega
  have b := G.gap6_cycle_bound (by omega) D (fun i hi =>
    ⟨(mem i).mp hi,by rw [(rows i).1,(mem i).mp hi]; norm_num⟩) closed
  dsimp only at b
  rw [card,seven,show (m : ℤ) = 9 by omega] at b
  norm_num at b

private def deficitAction (f : V → ℤ) (i : V) := ∑ j, G.E i j * f j

private lemma secondAction (f : V → ℤ) (a : ℤ)
    (support : ∀ j, f j ≠ 0 → G.weight j = a) (i : V) :
    G.neighbours (G.neighbours f) i =
      (m+4-G.weight i-a)*(∑ j, f j) - (5-G.weight i-a)*G.neighbours f i +
        (m+1+G.weight i)*f i - G.deficitAction f i := by
  have t (j) : G.A2 i j*f j =
      (m+4-G.weight i-a)*f j - (5-G.weight i-a)*(G.A i j*f j) +
      (if i = j then (m+1+G.weight i)*f j else 0) - G.E i j*f j := by
    by_cases h : f j = 0
    · simp [h]
    rw [← support j h,G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1]
    unfold weight
    split_ifs <;> ring
  have e : G.neighbours (G.neighbours f) i = ∑ j, G.A2 i j * f j := by
    simp only [neighbours,A2,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,
    neighbours,deficitAction]

private lemma equal_terms {α : Type} {s : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    {i : α} (hi : i ∈ s) : f i = g i := by
  have b := single_le_sum (s := s) (f := fun j => g j - f j)
    (fun j hj => sub_nonneg.mpr (h j hj)) hi
  rw [sum_sub_distrib] at b
  have := h i hi
  omega

private lemma exchange (f g : V → ℤ) :
    (∑ i, f i * G.neighbours g i) = ∑ i, g i * G.neighbours f i := by
  simp only [neighbours,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i]; ring

-- The excess above the minimal row weight is twice f. Exactly four
-- vertices have excess two. The other three low vertices see all four.
private lemma seven_excess (hm : m = 11) (seven : G.T p = -7)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    ∃ f : V → ℤ, (∑ i, f i) = 4 ∧
      ∀ i, (G.weight i = 0 ∧ f i = 0 ∧ G.w i = 2 ∧ G.countLow i = 3 ∧
          G.neighbours f i = 2-G.loss i) ∨
        (G.weight i = 1 ∧ f i = 0 ∧ G.w i = 6 ∧ G.countLow i = 4 ∧
          G.neighbours f i = 4 ∧ G.loss i = 6) ∨
        (G.weight i = 1 ∧ f i = 1 ∧ G.w i = 8 ∧ G.countLow i = 5 ∧
          G.neighbours f i = 2 ∧ G.loss i = 4) := by
  have h := G.two_degrees_of_positive_rows (by omega) floor
  have C : SplitRows G := ⟨h.1⟩
  have normal := (G.seven_low_rows (by omega) seven floor).1
  let f := fun i => G.countLow i - 3 - G.weight i
  have wt : ∑ i, G.weight i = 7 := by rw [SplitRows.wt,seven]; decide
  have eq (i) : G.w i = 2 + 4*G.weight i + 2*f i := by
    unfold f; linarith only [(C.rows i).2.1,seven]
  have sum : ∑ i, f i = 4 := by
    have e := C.total
    simp only [W,eq,sum_add_distrib,← mul_sum,wt,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at e
    omega
  have cnt (i) : G.countLow i ≤ 7-G.weight i := by
    have pt (j) (_ : j ∈ univ) :
        G.A i j * G.weight j + (if i = j then G.weight i else 0) ≤ G.weight j := by
      by_cases ne : i = j
      · subst j; simp [G.loopless]
      rcases G.zero_one i j with u|u <;> simp [ne,u]
      have := C.binary j
      omega
    have e := sum_le_sum pt
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ i),wt] at e
    exact le_sub_iff_add_le.mpr e
  have range (i) : 0 ≤ f i ∧ f i ≤ 2*G.weight i := by
    have := cnt i
    have e := eq i
    rcases C.binary i with u|u
    · have l := h.2.2.2 i (by unfold weight at u; omega)
      unfold f at *; omega
    have := normal i (by unfold weight at u; omega)
    omega
  have act (i) : G.neighbours f i = 2 + 8*G.weight i - 4*f i - G.loss i := by
    have e : G.neighbours G.w i = 2*G.deg i + 4*G.countLow i + 2*G.neighbours f i := by
      have u (j) : G.A i j*G.w j = 2*G.A i j + 4*(G.A i j*G.weight j) +
          2*(G.A i j*f j) := by rw [eq]; ring
      simp only [neighbours,u,sum_add_distrib,← mul_sum,deg,countLow]
    obtain ⟨d,r,a⟩ := C.rows i
    have fe := eq i
    rcases C.binary i with u|u <;> rw [u] at d r a fe ⊢
    · linarith only [e,d,r,a,fe,seven,show (m:ℤ)=11 by omega]
    have z := range i
    have f0 : f i = 0 := by omega
    linarith only [e,d,r,a,fe,seven,f0,show (m:ℤ)=11 by omega]
  have support (i) (nz : f i ≠ 0) : G.weight i = 1 := by
    have := C.binary i; have := range i; omega
  have ub (i) : G.neighbours f i ≤ 4 :=
    le_trans (sum_le_sum (s := univ) fun j _ =>
      mul_le_of_le_one_left (range j).1 (by have := G.zero_one i j; omega)) sum.le
  have binary (i) : f i = 0 ∨ f i = 1 := by
    have := range i
    have := C.binary i
    by_contra! no
    have fi : f i = 2 := by omega
    have x := support i (by omega)
    have e := G.secondAction f 1 support i
    have r := act i
    have v : G.deficitAction f i ≤ 2*G.loss i := by
      unfold loss deficitAction
      rw [mul_sum]
      exact sum_le_sum fun j _ => by
        linarith only [mul_le_mul_of_nonneg_left (range j).2 (G.E_nonneg i j)]
    have u : G.neighbours (G.neighbours f) i ≤ 2*G.deg i + 2*G.countLow i := by
      unfold deg countLow
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have b : G.neighbours f j ≤ 2+2*G.weight j := by
        have := ub j; have := act j; have := range j; have := C.lossBounds j; omega
      linarith only [mul_le_mul_of_nonneg_left b (G.a0 i j)]
    rw [x,fi,sum,show (m:ℤ) = 11 by omega] at e
    have c : G.countLow i = 6 := by unfold f at fi; omega
    linarith only [e,v,u,c,(C.rows i).1,x,r,fi,(C.lossBounds i).1,show (m:ℤ)=11 by omega]
  have full (i) (x : G.weight i = 1) (z : f i = 0) :
      G.neighbours f i = 4 ∧ G.loss i = 6 := by
    have := eq i; have := ub i; have := C.lossBounds i; have := act i; omega
  refine ⟨f,sum,fun i => ?_⟩
  have e := eq i
  have a := act i
  rcases C.binary i with x|x
  · rcases binary i with z|z
    · have := full i x z
      right; left
      unfold f at *; omega
    right; right
    have g (j) (_ : j ∈ univ) : G.weight j - f j ≤ G.A i j*(G.weight j - f j) := by
      rcases C.binary j with y|y
      · rcases binary j with q|q
        · have b := equal_terms (s := univ) (f := fun k => G.A j k*f k) (g := f)
            (fun k _ => mul_le_of_le_one_left (range k).1 (by have := G.zero_one j k; omega))
            (show (∑ k, f k) ≤ G.neighbours f j by rw [sum,(full j y q).1]) (mem_univ i)
          rw [z,G.symm] at b
          rw [show G.A i j = 1 by omega,one_mul]
        simp [y,q]
      have := range j
      simp [y,show f j = 0 by omega]
    have l := sum_le_sum g
    simp only [mul_sub,sum_sub_distrib,wt,sum] at l
    change 7-4 ≤ G.countLow i - G.neighbours f i at l
    have pt (j) (_ : j ∈ univ) : G.A i j*(G.weight j - f j) ≤ G.weight j - f j := by
      apply mul_le_of_le_one_left _ (by have := G.zero_one i j; omega)
      have := C.binary j; have := binary j; have := range j; omega
    have u := sum_le_sum pt
    simp only [mul_sub,sum_sub_distrib,wt,sum] at u
    change G.countLow i - G.neighbours f i ≤ 7-4 at u
    have c : G.countLow i = 5 := by unfold f at z; omega
    omega
  have r := range i
  have c : G.countLow i = 3 := by unfold f at r; omega
  left; omega

-- On the normal rows let l record the deficit sent to low vertices.
-- The two-step identities determine its first moment and the action of A.
private lemma seven_transport (hm : m = 11) (seven : G.T p = -7)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    ∃ g l : V → ℤ, (∑ i, g i) = 3 ∧ (∑ i, l i) = 16 ∧
      ∀ i, (G.weight i = 0 ∧ g i = 0 ∧ G.w i = 2 ∧ l i = G.loss i ∧
        0 ≤ l i ∧ l i ≤ 2 ∧ G.neighbours g i = 1+l i ∧ G.neighbours l i = 8-l i) ∨
        (G.weight i = 1 ∧ l i = 0 ∧ (g i = 0 ∨ g i = 1 ∧ 12 ≤ G.neighbours l i)) := by
  obtain ⟨f,sf,rows⟩ := G.seven_excess hm seven floor
  have C : SplitRows G := ⟨(G.two_degrees_of_positive_rows (by omega) floor).1⟩
  let g := fun i => G.weight i - f i
  let l := fun i => 2+2*g i-G.neighbours f i
  have sg : ∑ i, g i = 3 := by simp [g,sum_sub_distrib,SplitRows.wt,seven,sf]
  have support (i) (nz : f i ≠ 0) : G.weight i = 1 := by have := rows i; omega
  have sl : ∑ i, l i = 16 := by
    have d : ∑ i, G.neighbours f i = 26*∑ i, f i := by
      have z := G.exchange (fun _ => 1) f
      simp only [one_mul,neighbours,mul_one] at z
      unfold neighbours
      rw [z,mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases a : f i = 0
      · simp [a]
      change f i * G.deg i = _
      rw [show G.deg i = 26 by have := (C.rows i).1; have := support i a; omega,mul_comm]
    simp only [l,sum_sub_distrib,sum_add_distrib,← mul_sum,sg,d,sf,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    omega
  have ef (i) (x : G.weight i = 0) : G.deficitAction f i = G.loss i := by
    refine sum_congr rfl fun j _ => ?_
    rcases rows j with ⟨y,z,_⟩|⟨y,_,w,_,_,loss⟩|⟨y,z,_⟩
    · rw [y,z]
    · have a := equal_terms (s := univ) (f := fun k => G.E j k*G.weight k)
        (g := G.E j) (fun k _ => mul_le_of_le_one_right (G.E_nonneg j k)
          (by have := C.binary k; omega)) (show G.w j ≤ G.loss j by omega) (mem_univ i)
      rw [x,G.E_symm] at a
      rw [show G.E i j = 0 by omega,zero_mul,zero_mul]
    rw [y,z]
  refine ⟨g,l,sg,sl,fun i => ?_⟩
  have ag : G.neighbours g i = G.countLow i - G.neighbours f i := by
    simp [g,countLow,neighbours,mul_sub,sum_sub_distrib]
  have al : G.neighbours l i = 2*G.deg i + 2*G.neighbours g i -
      G.neighbours (G.neighbours f) i := by
    have e (j) : G.A i j*l j = 2*G.A i j + 2*(G.A i j*g j) -
        G.A i j*G.neighbours f j := by unfold l; ring
    simp only [neighbours,e,sum_sub_distrib,sum_add_distrib,← mul_sum,deg]
  have a2 := G.secondAction f 1 support i
  rw [sf,show (m:ℤ) = 11 by omega] at a2
  have d := (C.rows i).1
  have eg : g i = G.weight i - f i := rfl
  have el : l i = 2+2*g i-G.neighbours f i := rfl
  rcases rows i with ⟨x,z,w,c,af⟩|⟨x,z,w,c,af,_⟩|⟨x,z,w,c,af,_⟩
  · rw [x,ef i x,z] at a2
    have := C.lossBounds i
    left; omega
  · rw [x,z] at a2
    have pos : 0 ≤ G.deficitAction f i :=
      sum_nonneg fun j _ => mul_nonneg (G.E_nonneg i j) (by have := rows j; omega)
    right; omega
  right; omega

private lemma seven_closed (hm : m = 11) (seven : G.T p = -7)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    ∃ D : Finset V, D.card = 42 ∧ (∀ i ∈ D, G.x p i = 0 ∧ G.w i = 2) ∧
      ∀ i ∈ D, ∀ j ∉ D, G.E i j = 0 := by
  obtain ⟨g,l,sg,sl,rows⟩ := G.seven_transport hm seven floor
  have C : SplitRows G := ⟨(G.two_degrees_of_positive_rows (by omega) floor).1⟩
  have wt : ∑ i, G.weight i = 7 := by rw [SplitRows.wt,seven]; decide
  have range (i) : 0 ≤ l i ∧ l i ≤ 2 := by have := rows i; omega
  have support (i) (nz : l i ≠ 0) : G.weight i = 0 := by have := rows i; omega
  have ub (i) : G.neighbours l i ≤ 16 := le_trans
    (sum_le_sum (s := univ) fun j _ =>
      mul_le_of_le_one_left (range j).1 (by have := G.zero_one i j; omega)) sl.le
  have nn (i) : 0 ≤ G.neighbours l i :=
    sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (range j).1
  have mass : (∑ i, g i * G.neighbours l i) = 16 + ∑ i, l i ^ 2 := by
    have pt (i) : l i*G.neighbours g i = l i+l i^2 := by
      rcases rows i with ⟨_,_,_,_,_,_,a,_⟩|⟨_,a,_⟩ <;> rw [a] <;> ring
    rw [G.exchange]
    simp only [pt,sum_add_distrib,sl]
  have lower : 36 ≤ ∑ i, g i * G.neighbours l i := by
    rw [show 36 = 12*(∑ i, g i) by rw [sg]; decide,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := rows i
    rcases show g i = 0 ∨ g i = 1 by omega with h|h <;> rw [h] <;> omega
  have hit : ∃ i, l i = 2 := by
    by_contra! h
    have b : (∑ i, l i^2) ≤ ∑ i, l i := by
      apply sum_le_sum
      intro i _
      have := range i
      rcases show l i = 0 ∨ l i = 1 by have := h i; omega with e|e <;> rw [e] <;> decide
    omega
  have colors (i j) (x : G.weight i = 0) (t : l i = 2) (z : G.weight j = 0) :
      G.E i j = 0 := by
    have r := rows i
    have eq := equal_terms (s := univ) (f := fun k => G.E i k*G.weight k) (g := G.E i)
      (fun k _ => mul_le_of_le_one_right (G.E_nonneg i k) (by have := C.binary k; omega))
      (show G.w i ≤ G.loss i by omega) (mem_univ j)
    rw [z,mul_zero] at eq
    exact eq.symm
  have zero (i) (t : l i = 2) : G.deficitAction l i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases z : l j = 0
    · rw [z,mul_zero]
    rw [colors i j (support i (by omega)) t (support j z),zero_mul]
  have sq : (∑ i, l i^2) = 32 := by
    obtain ⟨i,hi⟩ := hit
    have x := support i (by omega)
    have r := rows i
    have e := G.secondAction l 0 support i
    rw [sl,x,zero i hi,show (m:ℤ) = 11 by omega] at e
    have c := (C.rows i).2.1
    have full (j) : G.A i j * G.weight j = g j := by
      have p1 (k) (_ : k ∈ univ) : G.A i k*g k ≤ g k := by
        apply mul_le_of_le_one_left (by have := rows k; omega) (by have := G.zero_one i k; omega)
      have p2 (k) (_ : k ∈ univ) : G.A i k*g k ≤ G.A i k*G.weight k :=
        mul_le_mul_of_nonneg_left (by have := rows k; omega) (G.a0 i k)
      have t := equal_terms p1 (show (∑ k, g k) ≤ G.neighbours g i by omega) (mem_univ j)
      exact (equal_terms p2 (show G.countLow i ≤ G.neighbours g i by omega) (mem_univ j)).symm.trans t
    have act (j) : G.A i j * G.neighbours l j =
        8*G.A i j - G.A i j*l j - 8*g j + g j*G.neighbours l j := by
      rcases rows j with ⟨_,z,_,_,_,_,_,a⟩|⟨y,z,_⟩
      · rw [z,a]; ring
      have t := full j
      rw [y,mul_one] at t
      rw [z,t]; ring
    have a : G.neighbours (G.neighbours l) i =
        8*G.deg i-G.neighbours l i-8*3+(16+∑ j, l j^2) := by
      rw [neighbours]
      simp only [act,sum_add_distrib,sum_sub_distrib,← mul_sum,sg,mass]
      rfl
    have := (C.rows i).1
    omega
  have all (i) : l i = 0 ∨ l i = 2 := by
    have t (j) (_ : j ∈ univ) : l j^2 ≤ 2*l j := by
      obtain ⟨a,b⟩ := range j
      nlinarith
    have a := equal_terms t (by rw [← mul_sum,sl,sq]; decide) (mem_univ i)
    rcases mul_eq_zero.mp (show l i*(l i-2) = 0 by linarith) with z|z <;> omega
  have sat (i) : 16*g i = g i*G.neighbours l i := by
    have t (j) (_ : j ∈ univ) : g j*G.neighbours l j ≤ 16*g j := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (ub j) (by have := rows j; omega)
    exact (equal_terms t (by rw [← mul_sum,sg,mass,sq]; decide) (mem_univ i)).symm
  have vanish (i) (x : G.weight i = 0) : G.deficitAction l i ≤ 0 := by
    have lower (j) : 8-8*G.weight j-l j+16*g j ≤ G.neighbours l j := by
      have a := sat j
      have := rows j; have := nn j
      rcases show g j = 0 ∨ g j = 1 by omega with z|z <;> rw [z] at a <;> omega
    have t (j) (_ : j ∈ univ) :
        8*G.A i j-8*(G.A i j*G.weight j)-G.A i j*l j+16*(G.A i j*g j) ≤
          G.A i j*G.neighbours l j := by
      linarith only [mul_le_mul_of_nonneg_left (lower j) (G.a0 i j)]
    have b := sum_le_sum t
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at b
    change 8*G.deg i-8*G.countLow i-G.neighbours l i+16*G.neighbours g i ≤
      G.neighbours (G.neighbours l) i at b
    have e := G.secondAction l 0 support i
    rw [sl,x,show (m:ℤ) = 11 by omega] at e
    have := rows i
    have := C.rows i
    omega
  let D := univ.filter fun i => G.weight i = 0 ∧ l i = 0
  have mem (i) : i ∈ D ↔ G.weight i = 0 ∧ l i = 0 := by simp [D]
  refine ⟨D,?_,?_,?_⟩
  · have pt (i) (_ : i ∈ univ) :
        (if i ∈ D then (2 : ℤ) else 0) = 2 - 2*G.weight i - l i := by
      simp only [mem]; have := rows i; have := all i; split <;> omega
    have t := sum_congr (s₁ := univ) rfl pt
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,wt,sl] at t
    omega
  · intro i hi
    have := rows i
    have u := (mem i).mp hi
    exact ⟨by unfold weight at u; omega,by omega⟩
  intro i hi j hj
  obtain ⟨x,z⟩ := (mem i).mp hi
  have := rows i
  rcases C.binary j with y|y
  · have a := single_le_sum (s := univ) (f := fun k => G.E i k * G.weight k)
      (fun k _ => mul_nonneg (G.E_nonneg _ _) (by have := C.binary k; omega)) (mem_univ j)
    change _ ≤ G.loss i at a
    rw [y,mul_one] at a
    have := G.E_nonneg i j
    omega
  have a := single_le_sum (s := univ) (f := fun k => G.E i k*l k)
    (fun k _ => mul_nonneg (G.E_nonneg _ _) (range k).1) (mem_univ j)
  change _ ≤ G.deficitAction l i at a
  rw [(all j).resolve_left (fun h => hj ((mem j).mpr ⟨y,h⟩))] at a
  linarith only [a,vanish i x,G.E_nonneg i j]

theorem fifty_seven_seven_exclusion (hm : m = 11) (seven : G.T p = -7)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) : False := by
  obtain ⟨D,card,n,c⟩ := G.seven_closed hm seven floor
  have b := G.gap6_cycle_bound (by omega) D n c
  dsimp only at b
  rw [card,seven,show (m : ℤ) = 11 by omega] at b
  norm_num at b

section FortyOne
variable (G : BookGraph (4*m+13) m (m+6))
private lemma missed (three : G.T p = -3) (i : V) :
    ∑ j, (1-G.A i j)*G.weight j = 3-G.countLow i := by
  simp [sub_mul,sum_sub_distrib,countLow,SplitRows.wt,three]

private lemma count_bound (C : SplitRows G) (three : G.T p = -3) (i : V) :
    G.countLow i + G.weight i ≤ 3 := by
  have t := single_le_sum (s := univ) (f := fun j => (1-G.A i j)*G.weight j)
    (fun j _ => mul_nonneg (by have := G.zero_one i j; omega) (by have := C.binary j; omega))
    (mem_univ i)
  rw [G.missed three,G.loopless] at t
  omega

private lemma triangle_edge (C : SplitRows G) (three : G.T p = -3) (i j : V)
    (x : G.weight i = 1) (u : G.countLow i = 2) (y : G.weight j = 1) (ne : i ≠ j) :
    G.A i j = 1 := by
  have t (k) (_ : k ∈ univ) : (if i = k then (1:ℤ) else 0) ≤ (1-G.A i k)*G.weight k := by
    by_cases h : i = k
    · subst k; simp [x,G.loopless]
    rw [if_neg h]
    exact mul_nonneg (by have := G.zero_one i k; omega) (by have := C.binary k; omega)
  have e := equal_terms t (by rw [G.missed three,u]; simp) (mem_univ j)
  rw [if_neg ne,y,mul_one] at e
  omega

private lemma forty_one_shape (hm : m = 7) (three : G.T p = -3)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    (∀ i, G.weight i = 1 → G.w i = 6 ∧ G.countLow i = 2) ∧
    (∀ i, G.weight i = 0 → (G.w i = 2 ∧ G.countLow i = 1) ∨
      (G.w i = 4 ∧ G.countLow i = 2)) := by
  have C : SplitRows G := ⟨G.three_two_degrees (.inl hm) three⟩
  have wt : ∑ i, G.weight i = 3 := by rw [SplitRows.wt,three]; decide
  have w (i) : G.w i = 2*G.weight i+2*G.countLow i := by
    linarith only [(C.rows i).2.1,three]
  have low (i) (x : G.weight i = 1) :
      G.w i = 4 ∧ G.countLow i = 1 ∨ G.w i = 6 ∧ G.countLow i = 2 := by
    have := G.three_low_nonisolated (.inl hm) three floor i (by unfold weight at x; omega)
    have := G.count_bound C three i
    have := w i; omega
  have pos (i) : 2+2*G.weight i ≤ G.w i := by
    rcases C.binary i with x|x
    · have := low i x; omega
    have := floor i (by unfold weight at x; omega)
    have := G.w_nonneg i; have := w i; omega
  have normal (i) (x : G.weight i = 0) :
      (G.w i = 2 ∧ G.countLow i = 1) ∨ (G.w i = 4 ∧ G.countLow i = 2) := by
    have b : 2*G.deg i+2*G.countLow i ≤ G.neighbours G.w i := by
      unfold deg countLow
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun j _ => by
        linarith only [mul_le_mul_of_nonneg_left (pos j) (G.a0 i j)]
    obtain ⟨d,r,a⟩ := C.rows i
    rw [x] at d r a
    have := C.lossBounds i; have := pos i; omega
  refine ⟨?_,normal⟩
  have pt (i) (_ : i ∈ univ) :
      76*G.weight i - 4*(G.weight i*G.w i) ≤ G.weight i*G.neighbours G.w i := by
    rcases C.binary i with x|x
    · have a := (C.rows i).2.2
      rw [x] at a ⊢
      linarith only [a,w i,x,(C.lossBounds i).2,three,show (m:ℤ)=7 by omega]
    simp [x]
  have qt (i) (_ : i ∈ univ) :
      G.w i*G.countLow i ≤ 3*G.w i-4+G.weight i*G.w i-8*G.weight i := by
    rcases C.binary i with x|x
    · rcases low i x with ⟨u,v⟩|⟨u,v⟩ <;> rw [x,u,v] <;> decide
    rcases normal i x with ⟨u,v⟩|⟨u,v⟩ <;> rw [x,u,v] <;> decide
  have l := sum_le_sum pt
  have b := sum_le_sum qt
  have total : ∑ j, G.w j = 114 := by change G.W = _; rw [C.total]; omega
  rw [SplitRows.symmetric] at l
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,wt,total,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at l b
  intro i x
  rcases low i x with ⟨_,c⟩|e
  · have step (j) (_ : j ∈ univ) :
        G.weight j*G.w j ≤ 4*G.weight j+2*(G.A i j*G.weight j) := by
      rcases C.binary j with y|y
      · rcases low j y with ⟨u,_⟩|⟨u,v⟩
        · rw [u,y]; have := G.a0 i j; omega
        have ne : j ≠ i := by intro e; subst j; omega
        rw [G.symm,G.triangle_edge C three j i y v x ne,u,y]; decide
      simp [y]
    have z := sum_le_sum step
    rw [sum_add_distrib,← mul_sum,← mul_sum,wt] at z
    change _ ≤ 4*3+2*G.countLow i at z
    omega
  exact e

private def highRow (i : V) := G.countLow i-1-G.weight i
private def redLow (i : V) := ∑ j, G.A i j * G.E i j * G.weight j
private def highLoss := ∑ i, G.highRow i * G.loss i

private theorem evenDouble {N : ℕ} (M : Fin N → Fin N → ℤ)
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


private structure TriangleRows (G : BookGraph (4*m+13) m (m+6)) : Prop extends SplitRows G where
  hm : m = 7
  three : G.T p = -3
  rows41 : ∀ i, (G.weight i = 1 ∧ G.highRow i = 0 ∧ G.w i = 6 ∧ G.countLow i = 2) ∨
    (G.weight i = 0 ∧ G.highRow i = 1 ∧ G.w i = 4 ∧ G.countLow i = 2) ∨
    (G.weight i = 0 ∧ G.highRow i = 0 ∧ G.w i = 2 ∧ G.countLow i = 1)

namespace TriangleRows
variable {G : BookGraph (4*m+13) m (m+6)} (T : TriangleRows G)
include T

private lemma sy : ∑ i, G.weight i = 3 := by rw [SplitRows.wt,T.three]; decide
private lemma sh : ∑ i, G.highRow i = 10 := by
  have t (i) : G.w i = 2+4*G.weight i + 2*G.highRow i := by have := T.rows41 i; omega
  have u := T.toSplitRows.total
  simp only [W,t,sum_add_distrib,← mul_sum,T.sy,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at u
  have := T.hm; have := T.three; omega

private lemma sd : ∑ i, G.loss i = 18 := by
  unfold loss
  rw [sum_comm]
  have e (i) : ∑ j, G.E j i*G.weight i = 6*G.weight i := by
    simp_rw [fun j => G.E_symm j i,← sum_mul]
    change G.w i * G.weight i = _
    rcases T.rows41 i with ⟨x,_,u,_⟩|⟨x,_⟩|⟨x,_⟩ <;> simp [x]
    exact u
  simp only [e,← mul_sum,T.sy]
  decide

private lemma ah (i) : G.neighbours G.highRow i =
    6+4*G.weight i-5*G.highRow i-G.loss i := by
  have t (j) : G.A i j*G.w j = 2*G.A i j+4*(G.A i j*G.weight j)+2*(G.A i j*G.highRow j) := by
    have e : G.w j = 2+4*G.weight j + 2*G.highRow j := by have := T.rows41 j; omega
    rw [e]; ring
  have e : G.neighbours G.w i = 2*G.deg i+4*G.countLow i+2*G.neighbours G.highRow i := by
    simp only [neighbours,t,sum_add_distrib,← mul_sum,deg,countLow]
  obtain ⟨d,r,a⟩ := T.toSplitRows.rows i
  have := T.three; have := T.hm
  rcases T.toSplitRows.binary i with u|u <;> rw [u] at a <;> have := T.rows41 i <;> omega

private lemma lowMass : ∑ i, G.weight i * G.loss i = 10 := by
  have a := G.exchange G.weight G.highRow
  have l (i) : G.weight i * G.neighbours G.highRow i =
      10*G.weight i - G.weight i*G.loss i := by
    rw [T.ah]
    rcases T.rows41 i with ⟨x,h,_⟩|⟨x,h,_⟩|⟨x,h,_⟩ <;> rw [x,h] <;> ring
  have r (i) : G.highRow i * G.neighbours G.weight i = 2*G.highRow i := by
    change G.highRow i * G.countLow i = _
    rcases T.rows41 i with ⟨_,h,_,c⟩|⟨_,h,_,c⟩|⟨_,h,_,c⟩ <;> rw [h,c] <;> decide
  simp only [l,r,sum_sub_distrib,← mul_sum,T.sy,T.sh] at a
  omega

private lemma ad (i) : G.neighbours G.loss i =
    8 - 4*G.highRow i - 2*G.weight i + G.weight i*G.loss i +
      G.deficitAction G.highRow i := by
  have a := G.secondAction G.highRow 0 (fun j nz => by have := T.rows41 j; omega) i
  have t (j) : G.A i j*G.neighbours G.highRow j =
      6*G.A i j + 4*(G.A i j*G.weight j) - 5*(G.A i j*G.highRow j) - G.A i j*G.loss j := by
    rw [T.ah]; ring
  rw [neighbours] at a
  simp only [t,sum_add_distrib,sum_sub_distrib,← mul_sum,T.sh] at a
  change 6*G.deg i + 4*G.countLow i - 5*G.neighbours G.highRow i - G.neighbours G.loss i = _ at a
  rw [T.ah,show (m:ℤ)=7 by have := T.hm; omega] at a
  have d := (T.toSplitRows.rows i).1
  rcases T.rows41 i with ⟨x,h,_,c⟩|⟨x,h,_,c⟩|⟨x,h,_,c⟩ <;>
    rw [x,h] at a ⊢ <;> linarith only [a,d,x,c,show (m:ℤ)=7 by have := T.hm; omega]

private lemma nonneg (i) : 0 ≤ G.loss i := (T.toSplitRows.lossBounds i).1

private lemma high (i) (hi : G.highRow i = 1) :
    G.loss i ≤ 1 ∧ G.neighbours G.loss i + G.loss i + G.redLow i ≤ 8 := by
  have r := T.rows41 i
  have nn : 0 ≤ G.neighbours G.highRow i :=
    sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (by have := T.rows41 j; omega)
  have a := T.ah i
  have l : G.loss i ≤ 1 := by omega
  have bound : G.loss i + G.deficitAction G.highRow i ≤ G.w i := by
    unfold loss deficitAction w
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add]
    exact mul_le_of_le_one_right (G.E_nonneg i j) (by have := T.rows41 j; omega)
  have red : 0 ≤ G.redLow i ∧ G.redLow i ≤ G.loss i := by
    constructor
    · exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (G.a0 _ _) (G.E_nonneg _ _))
        (by have := T.rows41 j; omega)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (G.E_nonneg _ _) (by have := G.zero_one i j; omega))
      (by have := T.rows41 j; omega)
  have ad := T.ad i
  rw [show G.weight i = 0 by omega,hi] at ad
  refine ⟨l,?_⟩
  by_cases z : G.redLow i = 0
  · omega
  have e : G.neighbours G.highRow i = 0 := by omega
  have rr := (G.gap6_odd_deficit_parity (by rw [T.hm]; decide) i).2.1
  have cap (j) (_ : j ∈ univ) :
      G.A i j*G.E i j + G.E i j*G.highRow j ≤ G.E i j := by
    have t : G.A i j*G.highRow j ≤ G.neighbours G.highRow i :=
      single_le_sum (s := univ) (f := fun k => G.A i k*G.highRow k)
        (fun k _ => mul_nonneg (G.a0 _ _) (by have := T.rows41 k; omega)) (mem_univ j)
    have := T.rows41 j
    rcases G.zero_one i j with u|u <;>
      rcases show G.highRow j = 0 ∨ G.highRow j = 1 by omega with v|v <;>
      rw [u,v] at t ⊢ <;> have := G.E_nonneg i j <;> omega
  have upper := sum_le_sum cap
  rw [sum_add_distrib] at upper
  change _ + G.deficitAction G.highRow i ≤ G.w i at upper
  have lower : G.redLow i ≤ ∑ j, G.A i j*G.E i j := sum_le_sum fun j _ =>
    mul_le_of_le_one_right (mul_nonneg (G.a0 _ _) (G.E_nonneg _ _)) (by have := T.rows41 j; omega)
  omega

private lemma missedLow (i j) (x : G.weight i = 1) (h : G.highRow j = 1)
    (z : G.A i j = 0) :
    2 + G.loss j + G.redLow j ≤ G.loss i ∧ G.loss j = G.redLow j + G.E i j := by
  have a := T.rows41 j
  have pt (k) : (if i = k then (1:ℤ) else 0) = (1-G.A j k)*G.weight k := by
    have e (u) (_ : u ∈ univ) :
        (if i = u then (1:ℤ) else 0) ≤ (1-G.A j u)*G.weight u := by
      by_cases ne : i = u
      · subst u; simp [x,G.symm j i,z]
      rw [if_neg ne]
      exact mul_nonneg (by have := G.zero_one j u; omega) (by have := T.rows41 u; omega)
    exact equal_terms e (by rw [G.missed T.three]; simp; omega) (mem_univ k)
  have lower (k) (_ : k ∈ univ) : G.weight k*G.loss k ≤
      G.A j k*G.loss k+(if i = k then G.loss k else 0) := by
    have e := pt k
    rcases T.toSplitRows.binary k with u|u
    · rw [u,mul_one] at e
      rw [u]
      split_ifs at * <;> rcases G.zero_one j k with b|b <;> rw [b] at e ⊢ <;> omega
    rw [u,zero_mul]
    exact add_nonneg (mul_nonneg (G.a0 _ _) (T.nonneg k)) (by split; exact T.nonneg _; exact le_rfl)
  have b := sum_le_sum lower
  rw [T.lowMass,sum_add_distrib,sum_ite_eq,if_pos (mem_univ i)] at b
  change 10 ≤ G.neighbours G.loss j + G.loss i at b
  have t (k) : G.E j k*G.weight k = G.A j k*G.E j k*G.weight k +
      (if i = k then G.E j k else 0) := by
    rw [show (if i = k then G.E j k else 0) = (if i = k then 1 else 0)*G.E j k by split <;> ring,pt]
    ring
  refine ⟨by have := (T.high j h).2; omega,?_⟩
  simp only [loss,t,sum_add_distrib,sum_ite_eq,mem_univ,if_true,redLow,G.E_symm j i]

private lemma lowBounds (i) (x : G.weight i = 1) :
    2 ≤ G.loss i ∧ G.loss i ≤ 5 ∧
      (G.loss i = 2 → G.highLoss ≤ 4) ∧ (G.loss i = 3 → G.highLoss ≤ 7) := by
  have r := T.rows41 i
  have e (j) : G.weight j = G.A i j*G.weight j + (if i = j then 1 else 0) := by
    by_cases ne : i = j
    · subst j; simp [x,G.loopless]
    rw [if_neg ne]
    rcases T.toSplitRows.binary j with y|y
    · rw [G.triangle_edge T.toSplitRows T.three i j x (by omega) y ne]; ring
    simp [y]
  have z (j) : 0 ≤ G.loss j := T.nonneg j
  have upper (j) (_ : j ∈ univ) :
      G.E i j*G.weight j + (if i = j then G.loss j else 0) ≤ G.weight j * G.loss j := by
    by_cases ne : i = j
    · subst j; simp [G.ed,x]
    rw [if_neg ne,add_zero]
    have b : G.E j i*G.weight i ≤ G.loss j :=
      single_le_sum (s := univ) (f := fun k => G.E j k*G.weight k)
        (fun k _ => mul_nonneg (G.E_nonneg _ _) (by have := T.rows41 k; omega)) (mem_univ i)
    rw [x,G.E_symm,mul_one] at b
    rw [mul_comm (G.weight j)]
    exact mul_le_mul_of_nonneg_right b (by have := T.rows41 j; omega)
  have cap := sum_le_sum upper
  rw [sum_add_distrib,T.lowMass,sum_ite_eq,if_pos (mem_univ i)] at cap
  change G.loss i + G.loss i ≤ 10 at cap
  let missedH := ∑ j, (1-G.A i j)*(G.highRow j*G.loss j)
  have rel : 10 - G.loss i + G.highLoss - missedH ≤ G.neighbours G.loss i := by
    have t (j) (_ : j ∈ univ) :
        G.weight j*G.loss j - (if i = j then G.loss j else 0) +
        G.highRow j*G.loss j - (1-G.A i j)*(G.highRow j*G.loss j) ≤ G.A i j*G.loss j := by
      have u : G.weight j*G.loss j - (if i = j then G.loss j else 0) =
          G.A i j*G.weight j*G.loss j := by
        have v := congrArg (· * G.loss j) (e j)
        simp only [add_mul,ite_mul,one_mul,zero_mul] at v
        linarith
      rw [u]
      have v := mul_le_of_le_one_left (mul_nonneg (G.a0 i j) (z j))
        (show G.weight j + G.highRow j ≤ 1 by have := T.rows41 j; omega)
      linarith only [v]
    have b := sum_le_sum t
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,T.lowMass,sum_ite_eq,
      if_pos (mem_univ i)] at b
    exact b
  have ad := T.ad i
  rw [x,show G.highRow i = 0 by omega] at ad
  have ef : G.deficitAction G.highRow i ≤ G.highLoss := by
    apply sum_le_sum
    intro j _
    have b : G.E j i*G.weight i ≤ G.loss j :=
      single_le_sum (s := univ) (f := fun k => G.E j k*G.weight k)
        (fun k _ => mul_nonneg (G.E_nonneg _ _) (by have := T.rows41 k; omega)) (mem_univ i)
    rw [x,G.E_symm,mul_one] at b
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left b (by have := T.rows41 j; omega)
  have f : G.loss i + G.deficitAction G.highRow i ≤ G.w i := by
    unfold loss deficitAction w
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add]; exact mul_le_of_le_one_right (G.E_nonneg i j) (by have := T.rows41 j; omega)
  have nn (j) : 0 ≤ G.redLow j := sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (G.a0 _ _) (G.E_nonneg _ _)) (by have := T.rows41 k; omega)
  have small (d : G.loss i ≤ 2) : missedH = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases h : G.highRow j = 1
    · rcases G.zero_one i j with u|u
      · have := T.missedLow i j x h u
        have := nn j; have := z j
        rw [show G.loss j = 0 by omega]; ring
      rw [u]; ring
    rw [show G.highRow j = 0 by have := T.rows41 j; omega]; ring
  refine ⟨by by_contra! a; have := small (by omega); omega,by omega,
    fun a => by have := small (by omega); omega,?_⟩
  intro d
  let blue := ∑ j, (1-G.A i j)*G.E i j
  have b1 : missedH ≤ blue := by
    apply sum_le_sum
    intro j _
    by_cases h : G.highRow j = 1
    · rcases G.zero_one i j with u|u
      · have := T.missedLow i j x h u
        have := nn j
        have := G.E_nonneg i j
        rw [u,h]; omega
      rw [u]; simp
    rw [show G.highRow j = 0 by have := T.rows41 j; omega,zero_mul,mul_zero]
    exact mul_nonneg (by have := G.zero_one i j; omega) (G.E_nonneg _ _)
  have b2 : blue + G.loss i ≤ G.w i := by
    unfold blue loss w
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases ne : i = j
    · subst j; simp [G.ed]
    have v := e j
    rw [if_neg ne] at v
    rcases T.toSplitRows.binary j with y|y <;> rcases G.zero_one i j with u|u <;>
      rw [y,u] at v ⊢ <;> have := G.E_nonneg i j <;> omega
  have par : blue % 2 = 0 := (G.gap6_odd_deficit_parity (by rw [T.hm]; decide) i).2.2
  omega

private lemma evenHigh : G.highLoss % 2 = 0 := by
  let M := fun i j => G.highRow i * (G.A i j * G.highRow j)
  have e := evenDouble M (fun i j => by unfold M; rw [G.symm j i]; ring)
    (fun i => by simp [M,G.loopless])
  have t (i) : ∑ j, M i j = G.highRow i - G.highRow i*G.loss i := by
    unfold M
    rw [← mul_sum]
    change G.highRow i * G.neighbours G.highRow i = _
    rw [T.ah]
    rcases T.rows41 i with ⟨x,h,_⟩|⟨x,h,_⟩|⟨x,h,_⟩ <;> rw [x,h] <;> ring
  simp only [t,sum_sub_distrib,T.sh] at e
  have := Int.even_iff.mp e
  unfold highLoss
  omega

end TriangleRows

private def oddRed (i : V) := ∑ j, G.A i j * (G.E i j % 2) * G.weight j
private def oddCross := ∑ i, (1-G.weight i)*G.oddRed i
private def lowSquare := ∑ i, G.weight i * G.loss i ^ 2

namespace TriangleRows
variable {G : BookGraph (4*m+13) m (m+6)} (T : TriangleRows G)
include T

private lemma cuts : G.lowSquare + 3*G.highLoss ≥ 52 ∧
    2*G.oddCross + 96 ≤ 2*G.lowSquare + 5*G.highLoss := by
  have pt (i) (_ : i ∈ univ) :
      10*(G.weight i*G.loss i) - G.weight i*G.loss i^2 +
          4*(G.loss i-G.weight i*G.loss i-G.highRow i*G.loss i) ≤
          G.loss i*G.neighbours G.highRow i + 8*G.highRow i -
          G.highRow i*G.loss i - G.highRow i*G.neighbours G.loss i ∧
      20*(G.weight i*G.loss i) - 2*(G.weight i*G.loss i^2) +
          7*(G.loss i-G.weight i*G.loss i-G.highRow i*G.loss i) +
          2*((1-G.weight i)*G.oddRed i) ≤
          2*(G.loss i*G.neighbours G.highRow i + 8*G.highRow i -
          G.highRow i*G.loss i - G.highRow i*G.neighbours G.loss i) := by
    have r : G.oddRed i ≤ G.redLow i ∧ G.oddRed i ≤ G.countLow i ∧ G.oddRed i ≤ G.loss i := by
      have l : G.oddRed i ≤ G.redLow i := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by have := G.E_nonneg i j; omega) (G.a0 i j)) (by have := T.rows41 j; omega)
      exact ⟨l,sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (G.a0 i j) (by omega)) (by have := T.rows41 j; omega)),
        l.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (G.E_nonneg _ _) (by have := G.zero_one i j; omega))
          (by have := T.rows41 j; omega))⟩
    rw [T.ah]
    rcases T.rows41 i with ⟨x,h,_⟩|⟨x,h,_⟩|⟨x,h,w,c⟩
    · rw [x,h]; constructor <;> linarith
    · obtain ⟨a,b⟩ := T.high i h
      have z : 0 ≤ G.redLow i := sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (G.a0 _ _) (G.E_nonneg _ _)) (by have := T.rows41 j; omega)
      rw [x,h]
      rcases show G.loss i = 0 ∨ G.loss i = 1 by have := T.nonneg i; omega with u|u <;>
        rw [u] at b ⊢ <;> constructor <;> linarith only [b,r.1,z]
    rw [x,h]
    have := T.toSplitRows.lossBounds i
    rcases show G.loss i = 0 ∨ G.loss i = 1 ∨ G.loss i = 2 by omega with u|u|u <;>
      rw [u] <;> constructor <;> omega
  have a := sum_le_sum fun i hi => (pt i hi).1
  have b := sum_le_sum fun i hi => (pt i hi).2
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,T.sh,T.sd,T.lowMass,
    G.exchange G.loss G.highRow] at a b
  unfold lowSquare highLoss oddCross
  omega

private lemma sharp : (∀ i, G.weight i = 1 → 3 ≤ G.loss i ∧ G.loss i ≤ 4) ∧
    G.highLoss ≤ 6 := by
  have a (i) (_ : i ∈ univ) :
      G.weight i*G.loss i^2 ≤ 7*(G.weight i*G.loss i)-10*G.weight i := by
    rcases T.toSplitRows.binary i with x|x
    · rw [x]
      obtain ⟨l,h,_⟩ := T.lowBounds i x
      nlinarith
    simp [x]
  have z := sum_le_sum a
  rw [sum_sub_distrib,← mul_sum,← mul_sum,T.lowMass,T.sy] at z
  change G.lowSquare ≤ _ at z
  have high : 4 < G.highLoss := by
    by_contra! h
    have eq : G.lowSquare = 40 := by have := T.cuts.1; omega
    have dv : 3 ∣ ∑ i, (G.weight i*G.loss i - 2*G.weight i) := by
      apply Finset.dvd_sum
      intro i hi
      have t := equal_terms a (by
        rw [sum_sub_distrib,← mul_sum,← mul_sum,T.lowMass,T.sy]
        change _ ≤ G.lowSquare
        omega) hi
      rcases T.toSplitRows.binary i with x|x
      · rw [x] at t ⊢
        rcases mul_eq_zero.mp (show (G.loss i-2)*(G.loss i-5) = 0 by linarith) with e|e <;> omega
      simp [x]
    rw [sum_sub_distrib,← mul_sum,T.lowMass,T.sy] at dv
    omega
  have lo (i) (x : G.weight i = 1) : 3 ≤ G.loss i := by
    have := T.lowBounds i x
    omega
  have ub (i) (x : G.weight i = 1) : G.loss i ≤ 4 := by
    have t (j) (_ : j ∈ univ) : 3*G.weight j+(if i = j then G.loss i-3 else 0) ≤
        G.weight j*G.loss j := by
      by_cases ne : i = j
      · subst j; rw [x]; omega
      rw [if_neg ne]
      rcases T.toSplitRows.binary j with y|y
      · rw [y]; have := lo j y; omega
      simp [y]
    have b := sum_le_sum t
    rw [sum_add_distrib,← mul_sum,T.sy,sum_ite_eq,if_pos (mem_univ i),T.lowMass] at b
    omega
  refine ⟨fun i x => ⟨lo i x,ub i x⟩,?_⟩
  have e : ∃ i, G.weight i = 1 ∧ G.loss i = 3 := by
    by_contra! no
    have t (i) : G.weight i*G.loss i = 4*G.weight i := by
      rcases T.toSplitRows.binary i with x|x
      · have := no i x; have := lo i x; have := ub i x; rw [x]; omega
      simp [x]
    have h := T.lowMass
    simp only [t,← mul_sum,T.sy] at h
    omega
  obtain ⟨i,x,d⟩ := e
  have := T.evenHigh
  have := (T.lowBounds i x).2.2.2 d
  omega

private lemma redBound : 2 ≤ G.oddCross := by
  let u := fun i j => G.A i j * (G.E i j % 2) * (1-G.weight j)
  have eq : G.oddCross = ∑ i, G.weight i * ∑ j, u i j := by
    simp only [oddCross,oddRed,u,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i,G.E_symm j i]; ring
  have pt (i) (_ : i ∈ univ) :
      4*G.weight i - G.weight i*G.loss i ≤ G.weight i*∑ j, u i j := by
    rcases T.toSplitRows.binary i with x|x
    · have r := T.rows41 i
      have e (j) (_ : j ∈ univ) : 2 ∣ G.A i j*G.E i j-G.E i j*G.weight j-u i j := by
        unfold u
        by_cases ne : i = j
        · subst j; simp [G.ed]
        rcases T.toSplitRows.binary j with y|y
        · rw [G.triangle_edge T.toSplitRows T.three i j x (by omega) y ne,y]
          omega
        rcases G.zero_one i j with v|v <;> rw [v,y] <;> omega
      have a := Finset.dvd_sum e
      rw [sum_sub_distrib,sum_sub_distrib] at a
      change 2 ∣ _ - G.loss i - ∑ j, u i j at a
      have b : 0 ≤ ∑ j, u i j := sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (G.a0 _ _) (by omega)) (by have := T.rows41 j; omega)
      have := T.sharp.1 i x
      have := (G.gap6_odd_deficit_parity (by rw [T.hm]; decide) i).2.1
      rw [x]; omega
    simp [x]
  have e := sum_le_sum pt
  rw [sum_sub_distrib,← mul_sum,T.lowMass,T.sy,← eq] at e
  exact e

private lemma impossible : False := by
  have e (i) : G.weight i*G.loss i^2 = 7*(G.weight i*G.loss i)-12*G.weight i := by
    rcases T.toSplitRows.binary i with x|x
    · have a := T.sharp.1 i x
      rcases show G.loss i = 3 ∨ G.loss i = 4 by omega with u|u <;> rw [x,u] <;> decide
    simp [x]
  have sq : G.lowSquare = 34 := by
    simp only [lowSquare,e,sum_sub_distrib,← mul_sum,T.sy,T.lowMass]
    decide
  have := T.redBound
  have := T.sharp.2
  have := T.cuts.2
  omega

end TriangleRows

/-- At order 41 a normal vertex of zero deficit is necessary. -/
theorem forty_one_clean (hm : m = 7) : ∃ i, G.x p i = 0 ∧ G.w i = 0 := by
  by_contra! floor
  obtain ⟨t,two⟩ := G.forty_one_positive hm floor
  obtain ⟨low,normal⟩ := G.forty_one_shape hm t floor
  have C : SplitRows G := ⟨two⟩
  refine TriangleRows.impossible (G := G) ⟨C,hm,t,fun i => ?_⟩
  have := C.binary i
  have := low i
  have := normal i
  unfold highRow
  omega

end FortyOne

section RowProducts
/-- Each octal digit is one entry, starting at the border in the units
place. The entries of the signed matrix are translated by two. -/
def rowDigit (u i : ℕ) : ℤ := ↑((u / 8^i) % 8)

private def initialSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => initialSum f n + f n

def position {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val+1

private lemma sumPosition (n : ℕ) (f : ℕ → ℤ) :
    initialSum f (n+1) = ∑ i : Option (Fin n), f (position i) := by
  rw [Fintype.sum_option]
  simp only [position]
  induction n with
  | zero => simp [initialSum]
  | succ n ih =>
    rw [initialSum,ih,Fin.sum_univ_castSucc]
    simp [add_assoc]

/-- Off-diagonal entries of the square relation and the commutator,
computed from two rows of each matrix. -/
def rowResiduals (n j a b e f : ℕ) : ℤ × ℤ :=
  (initialSum (fun k => (rowDigit a k-2)*(rowDigit b k-2)) (n+1) + 4*rowDigit e j,
   initialSum (fun k => (rowDigit a k-2)*rowDigit f k-rowDigit e k*(rowDigit b k-2)) (n+1))

theorem gap6_row_consistency (i j : Option V) (ne : i ≠ j) (a b e f : ℕ)
    (h : ∀ k, G.borderedAdjacency i k = rowDigit a (position k)-2 ∧
      G.borderedAdjacency j k = rowDigit b (position k)-2 ∧
      G.borderedDeficit i k = rowDigit e (position k) ∧
      G.borderedDeficit j k = rowDigit f (position k)) :
    rowResiduals (4*m+13) (position j) a b e f = (0,0) := by
  have B (k) : G.borderedAdjacency k j = rowDigit b (position k)-2 := by
    rw [← (h k).2.1]
    have r (s t) : G.borderedAdjacency s t = G.B s t := by cases s <;> cases t <;> rfl
    rw [r,r,G.symB]
  have K (k) : G.borderedDeficit k j = rowDigit f (position k) := by
    rw [← (h k).2.2.2]
    have r (s t) : G.borderedDeficit s t = G.K s t := by cases s <;> cases t <;> rfl
    rw [r,r,G.symK]
  have s := G.gap6_bordered_equations.1 i j
  have c := congrArg (fun M => M i j) G.gap6_bordered_equations.2
  simp only [Matrix.mul_apply,if_neg ne,B,K,fun k => (h k).1,fun k => (h k).2.2.1] at s c
  rw [← K i,(h j).2.2.1] at s
  simp only [rowResiduals,sumPosition,sum_sub_distrib,Prod.mk.injEq]
  constructor <;> linarith only [s,c]

set_option maxRecDepth 4096 in
theorem five_row_obstructions :
    rowResiduals 41 14
      14858869917126372335714926940504232667
      36126425311186989171658092272591614555
      36864 134221824 = (16,-2) ∧
    rowResiduals 49 15
      566368132026174555975510305337101227143849691
      611665138355771800983721857110254320725307995
      1649267539968 18446744073709551616 = (12,8) ∧
    rowResiduals 57 33
      9502080486519648179305227102866500394389959829415643
      10260576644225976319347956626382455123624832250196683
      10888445952 5149830563427181943580356771840 = (4,-2) ∧
    rowResiduals 65 35
      159418456771725225748210525033845496281964578212930100979419
      172171878581505688726647200642959450956957639841670906032843
      4503616807305216 329589156059339644389142833397760 = (8,4) ∧
    rowResiduals 73 8
      2674597883645896805026489591966233201749716708585118040500697097947
      2674597883645896805026489591966233201749716708585370241944588695259
      18015085706608640 562951161675776 = (72,4) := by
  decide +kernel

end RowProducts

/-- A clean vertex fixes how much of any deficit row lies in its neighbourhood. -/
theorem clean_neighbourhood (c : V) (x : G.x p c = 0) (z : G.w c = 0) (i : V) :
    2*(∑ j, G.A c j * G.E i j) =
      G.w i - 3*G.x p i - G.x p i^2 + 2*G.x p i*(4+G.x p i)*G.A c i := by
  have zero (k) : G.E c k = 0 := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := G.E c) (fun u _ => G.E_nonneg c u)).mp z k (mem_univ k)
  by_cases e : c = i
  · subst i; simp [zero,z,x]
  have ex := G.commutator_eq p c i
  rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,if_neg e] at ex
  simp only [zero,zero_mul,sub_zero,x,fun k => G.E_symm k i] at ex
  have a := G.rowW c
  rw [x,z] at a
  linarith only [a,G.rowW i,ex]

/-- At loss three, the deficit from a low vertex to the other low vertices
is at most its number of low neighbours whenever a clean vertex exists. -/
theorem three_clean_internal (size : m = 7 ∨ m = 9 ∨ m = 11) (three : G.T p = -3)
    (c : V) (x : G.x p c = 0) (z : G.w c = 0) :
    (∀ i, G.x p i = -1 → G.A c i = 0 ∧ G.S p i ≤ G.R p i) ∧
    (∑ i, G.x p i * G.R p i) ≤ ∑ i, G.x p i * G.S p i := by
  let C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  have pa (j) : G.A c j + G.weight j ≤ 1 := by
    have t : G.A c j * G.weight j ≤ G.countLow c :=
      single_le_sum (s := univ) (f := fun k => G.A c k * G.weight k)
        (fun k _ => mul_nonneg (G.a0 _ _) (by have := C.binary k; omega)) (mem_univ j)
    have a := (C.rows c).2.1
    have b : G.weight c = 0 := by simp [weight,x]
    rcases G.zero_one c j with u|u <;> rw [u] at t ⊢ <;> have := C.binary j <;> omega
  have low (i) (xi : G.x p i = -1) : G.A c i = 0 ∧ G.S p i ≤ G.R p i := by
    have nonedge : G.A c i = 0 := by
      have h := pa i; unfold weight at h; have := G.a0 c i; omega
    have eq := G.clean_neighbourhood c x z i
    have r := G.rowW i
    rw [xi,nonedge] at eq
    rw [three,xi] at r
    have ub (j) (_ : j ∈ univ) : G.A c j * G.E i j - G.E i j * G.x p j ≤ G.E i j := by
      have h := pa j
      unfold weight at h
      linarith only [mul_le_mul_of_nonneg_right h (G.E_nonneg i j)]
    have u := sum_le_sum ub
    rw [sum_sub_distrib] at u
    change _ - G.R p i ≤ G.w i at u
    exact ⟨nonedge,by linarith only [eq,r,u]⟩
  refine ⟨low,sum_le_sum fun i _ => ?_⟩
  rcases C.two i with u|u
  · rw [u]; linarith only [(low i u).2]
  simp [u]

section Independent
namespace SplitRows
variable {G : BookGraph (4*m+13) m (m+6)}

private lemma cross (i j : V) (x : G.weight i = 1) (y : G.weight j = 0) :
    (∑ k, G.A i k * G.E k j) = (∑ k, G.E i k * G.A k j) +
      G.countLow j - G.countLow i + 3*G.A i j + G.E i j - 2 := by
  have ne : i ≠ j := by rintro rfl; omega
  have a := G.commutator_eq p i j
  have h : G.x p i = -1 := by unfold weight at x; omega
  have u : G.x p j = 0 := by unfold weight at y; omega
  rw [sum_sub_distrib,G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,
    h,u,if_neg ne] at a
  have e (k) : G.countLow k = -G.S p k := by simp [countLow,weight,S]
  rw [e,e]
  linarith only [a]

end SplitRows

private lemma three_stats (C : SplitRows G) (three : G.T p = -3) :
    (∑ i, G.countLow i) = 6*m+12 ∧ (∑ i, G.countLow i^2) =
      12*m+24 - 3*(∑ i, G.weight i * G.countLow i) - ∑ i, G.weight i * G.loss i := by
  have wt : ∑ i, G.weight i = 3 := by rw [SplitRows.wt,three]; decide
  have t (i) : G.weight i * G.neighbours (fun _ => 1) i = (p-1)*G.weight i := by
    have d : G.neighbours (fun _ => 1) i = G.deg i := by simp [neighbours,deg]
    rw [d,(C.rows i).1]
    rcases C.binary i with u|u <;> rw [u] <;> ring
  have a := G.exchange G.weight (fun _ => 1)
  simp only [t,← mul_sum,wt,one_mul] at a
  change _ = ∑ i, G.countLow i at a
  refine ⟨by linarith only [a],?_⟩
  have e (i) : G.weight i * G.neighbours G.countLow i =
      (3*(m+2:ℤ)+m+2)*G.weight i - 3*(G.weight i*G.countLow i) - G.weight i*G.loss i := by
    rcases C.binary i with x|x
    · have h := G.secondAction G.weight 1 (fun j nz => (C.binary j).resolve_right nz) i
      change G.neighbours G.countLow i = _ - _ * G.countLow i + _ - G.loss i at h
      rw [wt,x] at h
      rw [h,x]; ring
    simp [x]
  have z := G.exchange G.weight G.countLow
  simp only [e,sum_sub_distrib,← mul_sum,wt] at z
  change _ = ∑ i, G.countLow i*G.countLow i at z
  simp only [pow_two]
  linarith only [z]

/-- Two moments of the number of low neighbours fix the distribution
of the positive normal rows once the low subgraph and its deficit are given. -/
theorem three_normal_counts (size : m = 7 ∨ m = 9 ∨ m = 11) (three : G.T p = -3) :
    let n := fun a => (#{i | G.x p i = 0 ∧ G.w i = a} : ℤ)
    let s := ∑ i, G.x p i * G.S p i
    let u := ∑ i, -G.x p i * (G.S p i)^2
    let l := ∑ i, G.x p i * G.R p i
    n 4 = 3*n 0 - 6 - s + u + l ∧ 2*n 6 = 2*m + 8 - 2*n 0 - u - l := by
  let C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  let b := fun (a : ℤ) i => if G.x p i = 0 ∧ G.w i = a then (1:ℤ) else 0
  have cnt (a) : (∑ i, b a i) = (#{i | G.x p i = 0 ∧ G.w i = a} : ℤ) := by
    simp [b]
  have e (i) :
      G.countLow i^2 - 4*G.countLow i + 3 =
        3*b 0 i - b 4 i + G.weight i*G.countLow i^2 -
          4*(G.weight i*G.countLow i) + 3*G.weight i ∧
      G.countLow i^2 - 3*G.countLow i + 2 =
        2*b 0 i + 2*b 6 i + G.weight i*G.countLow i^2 -
          3*(G.weight i*G.countLow i) + 2*G.weight i := by
    have r := (C.rows i).2.1
    have a := G.count_bound C three i
    rcases C.binary i with x|x
    · have h : G.x p i = -1 := by unfold weight at x; omega
      simp only [x,b,h]; norm_num
    have h : G.x p i = 0 := by unfold weight at x; omega
    have t : 0 ≤ G.countLow i := by have := G.w_nonneg i; omega
    have w : G.w i = 2*G.countLow i := by omega
    simp only [b,h,x,w]
    have ub : G.countLow i ≤ 3 := by omega
    interval_cases G.countLow i <;> norm_num
  have a := sum_congr (s₁ := univ) rfl (fun i _ => (e i).1)
  have d := sum_congr (s₁ := univ) rfl (fun i _ => (e i).2)
  obtain ⟨s1,s2⟩ := G.three_stats C three
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,cnt,s1,s2,SplitRows.wt,three] at a d
  have s (i) : G.x p i * G.S p i = G.weight i*G.countLow i := by
    simp [weight,countLow,S]
  have u (i) : -G.x p i * (G.S p i)^2 = G.weight i*G.countLow i^2 := by
    simp [weight,countLow,S]
  have l (i) : G.x p i * G.R p i = G.weight i*G.loss i := by simp [weight,loss,R]
  simp only [s,u,l]
  constructor <;> omega

-- Clean rows force all the deficit incident with an independent low
-- vertex onto neighbours of every clean vertex.
private lemma independent_support (C : SplitRows G) (three : G.T p = -3)
    (low : ∀ i, G.x p i = -1 → G.w i = 2) (c) (z : G.x p c = 0) (e : G.w c = 0) :
    ∀ j, G.loss j ≠ 0 → G.A j c = 1 ∧ G.weight j = 0 := by
  have act : ∑ j, G.loss j = 6 := by
    unfold loss
    rw [sum_comm]
    have a (i) : ∑ j, G.E j i*G.weight i = 2*G.weight i := by
      simp_rw [fun j => G.E_symm j i,← sum_mul]
      change G.w i * G.weight i = _
      rcases C.binary i with x|x
      · rw [low i (by unfold weight at x; omega)]
      simp [x]
    rw [show (∑ i, ∑ j, G.E j i*G.weight i) = ∑ i, 2*G.weight i from
        sum_congr rfl fun i _ => a i,← mul_sum,SplitRows.wt,three]; decide
  have u := G.clean_incidence C.two c z e
  have t (i) : -G.x p i * G.w i = 2*G.weight i := by
    rcases C.two i with a|a
    · rw [low i a,weight,mul_comm]
    simp [a,weight]
  have d (i) : G.R p i = -G.loss i := by simp [R,loss,weight]
  simp only [t,d,mul_neg,sum_neg_distrib,← mul_sum,SplitRows.wt,three] at u
  have eq (j) := equal_terms (s := univ) (f := fun k => G.A c k * G.loss k) (g := G.loss)
    (fun k _ => mul_le_of_le_one_left (C.lossBounds k).1 (by have := G.zero_one c k; omega))
    (by linarith only [act,u]) (mem_univ j)
  intro j hj
  have a : G.A c j = 1 := by
    rcases G.zero_one c j with h|h
    · have a1 := eq j
      rw [h,zero_mul] at a1; omega
    exact h
  have b : G.A c j*G.weight j ≤ G.countLow c :=
    single_le_sum (s := univ) (f := fun k => G.A c k * G.weight k)
      (fun k _ => mul_nonneg (G.a0 _ _) (by have := C.binary k; omega)) (mem_univ j)
  rw [a,one_mul] at b
  have := (C.rows c).2.1
  have := C.binary j
  unfold weight at *
  rw [G.symm]; omega

/-- If the three low vertices are independent, at least three normal
vertices have zero deficit. -/
theorem three_independent_clean (size : m = 7 ∨ m = 9 ∨ m = 11)
    (three : G.T p = -3) (low : ∀ i, G.x p i = -1 → G.w i = 2) :
    3 ≤ (univ.filter fun i => G.x p i = 0 ∧ G.w i = 0).card := by
  have C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  let D := univ.filter fun i => G.x p i = 0 ∧ G.w i = 0
  have clean : ∃ c ∈ D, True := by
    by_contra! h
    have floor (i) (x : G.x p i = 0) : G.w i ≠ 0 :=
      fun w => h i (by simp [D,x,w])
    obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.x p i ≠ 0 by
      change G.T p ≠ 0; omega)
    have a := (C.two i).resolve_right nz
    have := G.three_low_nonisolated size three floor i a
    have := low i a; omega
  obtain ⟨c,hc,_⟩ := clean
  obtain ⟨cz,cw⟩ := (mem_filter.mp hc).2
  have sup := G.independent_support C three low c cz cw
  have l0 (i) (x : G.weight i = 1) : G.loss i = 0 := by
    by_contra z
    have := sup i z; omega
  have lsum : ∑ i, G.weight i*G.loss i = 0 := sum_eq_zero fun i _ => by
    rcases C.binary i with x|x
    · rw [l0 i x,mul_zero]
    rw [x,zero_mul]
  have lowRow (i) (x : G.weight i = 1) : G.w i = 2 ∧ G.countLow i = 0 := by
    have a := low i (by unfold weight at x; omega)
    have := (C.rows i).2.1; omega
  have cases (i) : (i ∈ D ∧ G.countLow i = 0 ∧ G.w i = 0) ∨
      (i ∉ D ∧ G.countLow i = 0 ∧ G.w i = 2) ∨
      (i ∉ D ∧ G.countLow i = 1 ∧ G.w i = 2) ∨
      (i ∉ D ∧ G.countLow i = 2 ∧ G.w i = 4) ∨
      (i ∉ D ∧ G.countLow i = 3 ∧ G.w i = 6) := by
    simp only [D,mem_filter,mem_univ,true_and]
    have := G.count_bound C three i
    have := (C.rows i).2.1
    have := G.w_nonneg i
    have := C.binary i
    have := lowRow i
    unfold weight at *; omega
  have pt (i) (_ : i ∈ univ) :
      G.countLow i^2-4*G.countLow i+3 ≤
        (if i ∈ D then (3:ℤ) else 0)+3*G.weight i := by
    have := (C.rows i).2.1
    rcases cases i with ⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩ <;>
      simp only [u,h,if_true,if_false] <;> omega
  obtain ⟨s1,s2⟩ := G.three_stats C three
  have st : ∑ i, G.weight i*G.countLow i = 0 := sum_eq_zero fun i _ => by
    rcases C.binary i with u|u
    · rw [(lowRow i u).2,mul_zero]
    rw [u,zero_mul]
  rw [st,mul_zero,sub_zero] at s2
  have a := sum_le_sum pt
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s1,s2,lsum,SplitRows.wt,three] at a
  change 3 ≤ D.card
  by_contra! less
  have card : D.card = 2 := by omega
  have flat (i) : G.countLow i ≠ 2 := by
    have e := equal_terms pt (by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s1,s2,lsum,
        SplitRows.wt,three]; omega) (mem_univ i)
    intro t; rw [t] at e; have := C.binary i; split at e <;> omega
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.loss i ≠ 0 by
    have t := G.clean_incidence C.two c cz cw
    intro z
    have zero (i) := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.loss)
      (fun j _ => (C.lossBounds j).1)).mp z i (mem_univ i)
    have r (i) : G.R p i = 0 := by simpa [R,loss,weight] using zero i
    have nn : 0 ≤ ∑ j, -G.x p j * G.w j :=
      sum_nonneg fun j _ => mul_nonneg (by have := C.two j; omega) (G.w_nonneg _)
    simp only [r,mul_zero,sum_const_zero] at t; omega)
  have x := (sup i nz).2
  have all (j) (hj : j ∈ D) : G.A i j = 1 := by
    obtain ⟨u,v⟩ := (mem_filter.mp hj).2
    exact (G.independent_support C three low j u v i nz).1
  let H := univ.filter fun j => G.w j = 6
  have row (j) : G.A i j*G.w j = 2*G.A i j - (if j ∈ D then 2 else 0) +
      (if j ∈ H then 4*G.A i j else 0) := by
    simp only [H,mem_filter,mem_univ,true_and]
    rcases cases j with ⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩
    · norm_num [h,t,all j h]
    · norm_num [h,t]; ring
    · norm_num [h,t]; ring
    · exact (flat j u).elim
    norm_num [h,t]; ring
  have act : G.neighbours G.w i = 2*G.deg i - 4 + 4*(∑ j ∈ H, G.A i j) := by
    simp only [neighbours,row,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card,deg]
    norm_num
  have li := C.lossBounds i
  obtain ⟨d,r,u⟩ := C.rows i
  rw [x] at d r u
  have pos : 0 < G.countLow i := by omega
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, G.E i j*G.weight j ≠ 0 from nz)
  have y : G.weight j = 1 := by
    rcases C.binary j with b|b
    · exact b
    rw [b,mul_zero] at hj; contradiction
  have ee : 1 ≤ G.E i j := by rw [y,mul_one] at hj; have := G.E_nonneg i j; omega
  have bound : G.loss i ≤ 1 := by
    have b : ∑ k, G.A j k * G.E k i ≤ G.w i - G.loss i := by
      unfold w loss
      rw [← sum_sub_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [G.E_symm k i]
      rcases C.binary k with z|z
      · have a : G.A j k * G.weight k ≤ G.countLow j :=
          single_le_sum (s := univ) (f := fun t => G.A j t * G.weight t)
            (fun t _ => mul_nonneg (G.a0 _ _) (by have := C.binary t; omega)) (mem_univ k)
        rw [z,mul_one,(lowRow j y).2] at a
        rw [show G.A j k = 0 by have := G.a0 j k; omega,z]; ring_nf; exact le_rfl
      rcases G.zero_one j k with v|v <;> rw [v,z] <;> linarith [G.E_nonneg i k]
    have e := SplitRows.cross (G := G) j i y x
    rw [G.symm j i,G.E_symm j i,(lowRow j y).2] at e
    have nn : 0 ≤ ∑ k, G.E j k * G.A k i := sum_nonneg fun k _ =>
      mul_nonneg (G.E_nonneg _ _) (G.a0 _ _)
    have t : G.countLow i ≤ 2+G.A i j := by
      have a : (1-G.A i j)*G.weight j ≤ 3-G.countLow i := by
        rw [← G.missed three]
        exact single_le_sum (s := univ) (f := fun k => (1-G.A i k)*G.weight k)
          (fun k _ => mul_nonneg (by have := G.zero_one i k; omega) (by have := C.binary k; omega))
          (mem_univ j)
      rw [y] at a; omega
    have := flat i; have := G.zero_one i j
    have cap : G.loss i ≤ G.countLow i := by
      have cc : G.countLow c = 0 := by have := (C.rows c).2.1; unfold weight at this; omega
      have xi : G.x p i = 0 := by unfold weight at x; omega
      have ex := G.clean_neighbourhood c cz cw i
      rw [xi] at ex
      have p1 (k) (_ : k ∈ univ) : G.A c k * G.E i k + G.E i k*G.weight k ≤ G.E i k := by
        have a : G.A c k*G.weight k ≤ G.countLow c := single_le_sum (s := univ)
          (f := fun t => G.A c t * G.weight t)
          (fun t _ => mul_nonneg (G.a0 _ _) (by have := C.binary t; omega)) (mem_univ k)
        rcases C.binary k with y|y <;> rcases G.zero_one c k with v|v <;>
          rw [y,v] at a ⊢ <;> have := G.E_nonneg i k <;> omega
      have h := sum_le_sum p1
      rw [sum_add_distrib] at h
      change _ + G.loss i ≤ G.w i at h
      linarith only [h,ex,r,three]
    omega
  have := flat i
  have := G.count_bound C three i
  omega

end Independent

private lemma projected (f : V → ℤ) (j : V) (xj : G.weight j = 0)
    (hf : ∀ i, f i = 1 → G.weight i = 1) (bin : ∀ i, f i = 0 ∨ f i = 1) :
    G.neighbours (G.deficitAction f) j - G.deficitAction (G.neighbours f) j =
      ((∑ i, f i) * (2-G.countLow j) + ∑ i, f i * G.countLow i) -
      3*G.neighbours f j - G.deficitAction f j := by
  have e (i : V) (_ : i ∈ univ) :
      (∑ k, G.A j k * (G.E k i * f i)) - (∑ k, G.E j k * (G.A k i * f i)) =
      (f i * (2-G.countLow j) + f i * G.countLow i) - 3*(G.A j i * f i) - G.E j i * f i := by
    rcases bin i with u|u
    · simp [u]
    have h := SplitRows.cross (G := G) i j (hf i u) xj
    simp_rw [fun k => G.E_symm k j,fun k => G.symm k j] at h
    simp only [u,mul_one]
    simp_rw [fun k => G.E_symm k i,fun k => G.symm k i,mul_comm (G.A j _) (G.E i _),
      mul_comm (G.E j _) (G.A i _)]
    rw [G.symm j i,G.E_symm j i] at h
    linarith only [h]
  have z := sum_congr (s₁ := univ) rfl e
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at z
  rw [sum_comm (f := fun i k => G.A j k * (G.E k i * f i)),
    sum_comm (f := fun i k => G.E j k * (G.A k i * f i))] at z
  simp only [← mul_sum] at z
  exact z

set_option maxHeartbeats 3200000 in
private lemma five_profile (hm : m = 9 ∨ m = 11) (t : G.T p = -5)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    m = 11 ∧ ∀ i, (G.weight i = 1 ∧ (G.w i = 6 ∨ G.w i = 8)) ∨
      (G.weight i = 0 ∧ (G.w i = 2 ∨ G.w i = 4)) := by
  have size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have H := G.two_degrees_of_positive_rows size floor
  have C : SplitRows G := ⟨H.1⟩
  have odd : Odd m := by rcases hm with u|u <;> rw [u] <;> decide
  let f := fun i => G.w i-2-2*G.weight i
  have sy : ∑ i, G.weight i = 5 := by rw [SplitRows.wt,t]; decide
  have sf : ∑ i, f i = 4*m-12 := by
    simp only [f,sum_sub_distrib,← mul_sum,sy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change G.W - _ - _ = _
    rw [C.total,t]; omega
  have fe (i : V) : f i = G.w i-2-2*G.weight i := rfl
  have pos (i : V) : 0 ≤ f i := by
    have := fe i
    have := (G.gap6_odd_deficit_parity odd i).1
    have := G.w_nonneg i
    rcases C.two i with u|u
    · have := H.2.2.2 i u; unfold weight at *; omega
    have := floor i u
    unfold weight at *
    omega
  have neig (i : V) : G.neighbours f i = G.neighbours G.w i - 2*G.deg i - 2*G.countLow i := by
    have b (j) : G.A i j * f j = G.A i j * G.w j - 2*G.A i j - 2*(G.A i j*G.weight j) := by
      unfold f; ring
    simp only [neighbours,b,sum_sub_distrib,← mul_sum,deg,countLow]
  have low (i : V) (x : G.weight i = 1) :
      G.w i = 4 ∨ G.w i = 6 ∨ G.w i = 8 := by
    have b : G.countLow i + 1 ≤ 5 := by
      have pt (j : V) (_ : j ∈ univ) :
          G.A i j * G.weight j + (if i = j then 1 else 0) ≤ G.weight j := by
        by_cases a : i = j
        · subst j; simp [x,G.loopless]
        rw [if_neg a,add_zero]
        exact mul_le_of_le_one_left (by have := C.binary j; omega) (by have := G.zero_one i j; omega)
      have s := sum_le_sum pt
      rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ i),sy] at s
      exact s
    have := fe i; have := pos i; have := (C.rows i).2.1; omega
  have nl (i : V) (x : G.weight i = 1) :
      G.neighbours f i = 4*m+8 - 3*G.w i - 2*G.loss i := by
    obtain ⟨d,r,a⟩ := C.rows i
    rw [x] at d r a
    linarith only [neig i,d,r,a,t]
  have normal (i : V) (x : G.weight i = 0) :
      G.neighbours f i = 2*m+2 - 4*G.w i - 2*G.loss i ∧ (G.w i = 2 ∨ G.w i = 4 ∨ G.w i = 6) := by
    obtain ⟨d,r,a⟩ := C.rows i
    rw [x] at d r a
    have e : G.neighbours f i = 2*m+2 - 4*G.w i - 2*G.loss i := by
      linarith only [neig i,d,r,a,t]
    have b : 0 ≤ G.neighbours f i := sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (pos j)
    have := C.lossBounds i; have := pos i; have := fe i; have := (G.gap6_odd_deficit_parity odd i).1
    exact ⟨e,by omega⟩
  have sat (i : V) (x : G.weight i = 1) (w : G.w i = 4) :
      G.loss i = 4 ∧ ∀ j, 0 < f j → G.A i j = 1 := by
    have pt (j : V) (_ : j ∈ univ) : G.A i j * f j ≤ f j :=
      mul_le_of_le_one_left (pos j) (by have := G.zero_one i j; omega)
    have b : G.neighbours f i ≤ 4*m-12 := (sum_le_sum pt).trans sf.le
    have := nl i x; have := C.lossBounds i
    refine ⟨by omega,?_⟩
    intro j h
    have s : ∑ j, f j ≤ G.neighbours f i := by omega
    have q := equal_terms pt s (mem_univ j)
    rcases G.zero_one i j with u|u
    · simp [u] at q; omega
    exact u
  let M := fun i => if G.weight i = 1 ∧ G.w i = 4 then (1:ℤ) else 0
  have mb (i) : M i = 0 ∨ M i = 1 := by unfold M; split <;> omega
  have ml (i) (mi : M i = 1) : G.weight i = 1 ∧ G.w i = 4 := by simpa [M] using mi
  have large : ∃ j, G.weight j = 0 ∧ 4 ≤ G.w j := by
    by_contra! no
    have ub (i) (_ : i ∈ univ) : f i ≤ 4*G.weight i := by
      have := fe i
      rcases C.binary i with u|u
      · have := low i u; omega
      have := (normal i u).2; have := no i u; omega
    have b := sum_le_sum ub
    rw [sf,← mul_sum,sy] at b
    omega
  obtain ⟨v,xv,wv⟩ := large
  have count (j) (x : G.weight j = 0) (w : G.w j = 4) :
      G.countLow j = 3 := by have := (C.rows j).2.1; omega
  by_cases one : ∃ i, M i = 1
  case neg =>
    push Not at one
    have act (j) : 2*G.countLow j ≤ G.neighbours f j := by
      have l (i) (_ : i ∈ univ) : 2*(G.A j i*G.weight i) ≤ G.A j i*f i := by
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (G.a0 j i)
        rcases C.binary i with u|u
        · have a := one i
          simp [M,u] at a
          have := low i u; have := fe i; omega
        rw [u,mul_zero]; exact pos i
      have a := sum_le_sum l
      rw [← mul_sum] at a
      exact a
    have := act v; have := normal v xv; have := C.lossBounds v; have := (C.rows v).2.1
    refine ⟨by omega,fun i => ?_⟩
    rcases C.binary i with x|x
    · have a := one i
      simp [M,x] at a
      have := low i x
      omega
    have := act i; have := normal i x; have := C.lossBounds i; have := (C.rows i).2.1
    omega
  exfalso
  have lower : 3 ≤ ∑ j, M j := by
    obtain ⟨i,hi⟩ := one
    obtain ⟨x,w⟩ := ml i hi
    have pt (j) (_ : j ∈ univ) : G.weight j ≤ M j + G.A i j*G.weight j := by
      rcases C.binary j with y|y
      · by_cases a : G.w j = 4
        · simp [M,y,a,G.a0 i j]
        have e := (sat i x w).2 j (by have := low j y; have := fe j; omega)
        simp [M,y,a,e]
      simp [M,y]
    have b := sum_le_sum pt
    rw [sy,sum_add_distrib] at b
    change 5 ≤ _ + G.countLow i at b
    have := (C.rows i).2.1; omega
  have cover (j) (x : G.weight j = 0) (w : 4 ≤ G.w j) (i) : M i ≤ G.A j i*G.weight i := by
    rcases mb i with u|u
    · rw [u]; exact mul_nonneg (G.a0 _ _) (by have := C.binary i; omega)
    obtain ⟨y,d⟩ := ml i u
    rw [G.symm,(sat i y d).2 j (by have := fe j; omega),y,u,one_mul]
  have highBound : ∑ i, M i ≤ 4 := by
    have b := sum_le_sum (s := univ) fun i _ => cover v xv wv i
    change _ ≤ G.countLow v at b
    have := (normal v xv).2; have := (C.rows v).2.1; omega
  have big (j) (x : G.weight j = 0) (w : G.w j = 4) (i) : G.A j i * G.weight i = M i :=
    (equal_terms (s := univ) (fun i _ => cover j x (by omega) i)
      (show G.countLow j ≤ ∑ i, M i by rw [count j x w]; exact lower) (mem_univ i)).symm
  have heavyBound (i : V) (x : G.weight i = 1) (u : G.w i ≠ 4) :
      G.neighbours f i ≤ 4 := by
    have pt (j : V) (_ : j ∈ univ) :
        G.A i j * f j ≤ 4*G.weight j - 4*M j - (if i = j then 4 else 0) := by
      by_cases a : i = j
      · subst j; simp [M,u,G.loopless,x]
      rw [if_neg a,sub_zero]
      rcases C.binary j with b|b
      · have := low j b; have := fe j
        rcases G.zero_one i j with l|l <;> rw [l] <;> unfold M <;> split <;> omega
      rcases (normal j b).2 with e|e|e
      · have : f j = 0 := by have := fe j; omega
        simp [M,b,this]
      · have k := big j b e i
        simp [M,x,u,G.symm j i] at k
        simp [k,M,b]
      have a : G.A j i*f i ≤ G.neighbours f j :=
        single_le_sum (s := univ) (f := fun k => G.A j k*f k)
          (fun k _ => mul_nonneg (G.a0 _ _) (pos k)) (mem_univ i)
      rw [G.symm j i] at a
      have := (normal j b).1; have := C.lossBounds j
      have := low i x; have := fe i
      simp only [M,b,zero_ne_one,false_and,if_false]
      rcases G.zero_one i j with u|u <;> rw [u] at a ⊢ <;> omega
    have s := sum_le_sum pt
    simp only [sum_sub_distrib,← mul_sum,sy,sum_ite_eq,mem_univ,if_true] at s
    unfold neighbours; linarith only [s,lower]
  have m9 : (m:ℤ) = 9 := by
    by_contra h9
    have e (i) : M i = G.weight i := by
      rcases C.binary i with x|x
      · have w : G.w i = 4 := by
          by_contra no
          have := heavyBound i x no; have := nl i x; have := low i x; have := C.lossBounds i
          omega
        simp [M,x,w]
      simp [M,x]
    simp only [e,sy] at highBound
    omega
  have sm : ∑ i, M i = 3 := by
    have a := sum_le_sum (s := univ) fun i _ => cover v xv wv i
    change _ ≤ G.countLow v at a
    have := normal v xv; have := C.lossBounds v; have := (C.rows v).2.1
    have nn : 0 ≤ G.neighbours f v := sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (pos j)
    omega
  have normal9 (j) (x : G.weight j = 0) : G.w j = 2 ∨ G.w j = 4 := by
    have := normal j x; have := C.lossBounds j
    have nn : 0 ≤ G.neighbours f j := sum_nonneg fun k _ => mul_nonneg (G.a0 _ _) (pos k)
    omega
  have heavyW (i : V) (x : G.weight i = 1) (u : G.w i ≠ 4) : G.w i = 8 := by
    have := heavyBound i x u; have := nl i x; have := low i x; have := C.lossBounds i; omega
  have rl (i) (x : G.weight i = 1) : G.loss i = G.w i := by
    by_cases w : G.w i = 4
    · rw [(sat i x w).1,w]
    have := heavyBound i x w; have := nl i x; have := heavyW i x w; have := C.lossBounds i; omega
  have sd : (∑ i, G.weight i * G.countLow i) = 14 := by
    have e (i : V) : G.weight i * G.countLow i = 4*G.weight i - 2*M i := by
      have := (C.rows i).2.1
      rcases C.binary i with u|u
      · by_cases w : G.w i = 4
        · have d : G.countLow i = 2 := by omega
          simp [M,u,w,d]
        have := heavyW i u w
        have d : G.countLow i = 4 := by omega
        simp [M,u,w,d]
      simp [M,u]
    simp only [e,sum_sub_distrib,← mul_sum,sy,sm]
    decide
  have lowZero (i j) (x : G.weight i = 1) (z : G.weight j = 0) : G.E i j = 0 := by
    have a := equal_terms (s := univ) (f := fun k => G.E i k*G.weight k)
      (g := G.E i) (fun k _ => mul_le_of_le_one_right (G.E_nonneg i k)
        (by have := C.binary k; omega)) (show G.w i ≤ G.loss i by rw [rl i x]) (mem_univ j)
    simpa [z] using a.symm
  have loss (j) (z : G.weight j = 0) : G.loss j = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rcases C.binary i with x|x
    · rw [G.E_symm,lowZero i j x z,zero_mul]
    rw [x,mul_zero]
  let D := univ.filter fun i => G.weight i = 0 ∧ G.w i = 2
  have mem (i) : i ∈ D ↔ G.weight i = 0 ∧ G.w i = 2 := by simp [D]
  have card : D.card = 36 := by
    have pt (i) (_ : i ∈ univ) : (if i ∈ D then (2:ℤ) else 0) =
        4-G.w i + 4*(G.weight i-M i) := by
      simp only [mem]
      rcases C.binary i with a|a
      · by_cases w : G.w i = 4
        · norm_num [M,a,w]
        norm_num [M,a,heavyW i a w]
      rcases normal9 i a with w|w <;> norm_num [M,a,w]
    have b := sum_congr (s₁ := univ) rfl pt
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sy,sm] at b
    have a : ∑ i, G.w i = 132 := by change G.W = _; rw [C.total]; omega
    omega
  have closed (i) (hi : i ∈ D) (j) (hj : j ∉ D) : G.E i j = 0 := by
    obtain ⟨xi,wi⟩ := (mem i).mp hi
    rw [G.E_symm]
    rcases C.binary j with x|x
    · exact lowZero j i x xi
    have w := (normal9 j x).resolve_left (fun u => hj ((mem j).mpr ⟨x,u⟩))
    have a := G.projected G.weight j x (fun _ h => h) (fun k => (C.binary k).symm)
    change G.neighbours G.loss j - G.deficitAction G.countLow j =
      ((∑ k, G.weight k) * (2-G.countLow j) + ∑ k, G.weight k * G.countLow k) -
      3*G.countLow j - G.loss j at a
    rw [sy,sd,count j x w,loss j x] at a
    have u (k) (_ : k ∈ univ) : G.E j k*G.countLow k ≤ 3*G.E j k := by
      rcases C.binary k with y|y
      · rw [G.E_symm,lowZero k j y x]; simp
      have := normal9 k y; have := (C.rows k).2.1
      linarith only [mul_le_mul_of_nonneg_left (show G.countLow k ≤ 3 by omega) (G.E_nonneg j k)]
    have b : 4*G.countLow j ≤ G.neighbours G.loss j := by
      unfold countLow; rw [mul_sum]
      apply sum_le_sum
      intro k _
      rcases C.binary k with y|y
      · rw [rl k y,y]; have := low k y
        linarith only [mul_le_mul_of_nonneg_left (show 4 ≤ G.w k by omega) (G.a0 j k)]
      rw [y]; linarith only [mul_nonneg (G.a0 j k) (C.lossBounds k).1]
    have rev : (∑ k, 3*G.E j k) ≤ G.deficitAction G.countLow j := by
      rw [← mul_sum]; change 3*G.w j ≤ _
      rw [count j x w] at b; omega
    have q := equal_terms u rev (mem_univ i)
    rw [show G.countLow i = 2 by have := (C.rows i).2.1; omega] at q
    omega
  have a := G.gap6_cycle_bound (by omega) D (fun i hi =>
    ⟨by have := (mem i).mp hi; unfold weight at this; omega,((mem i).mp hi).2⟩) closed
  dsimp only at a
  rw [card,t,m9] at a
  norm_num at a

theorem forty_nine_five_exclusion (hm : m = 9) (t : G.T p = -5)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) : False := by
  have := (G.five_profile (.inl hm) t floor).1
  omega

section FortyNine
private def centre (i : V) := if G.weight i = 1 ∧ G.w i = 6 then (1:ℤ) else 0
private def middle (i : V) := if G.weight i = 0 ∧ G.w i = 4 then (1:ℤ) else 0
private def topRow (i : V) := if G.weight i = 0 ∧ G.w i = 6 then (1:ℤ) else 0
private def topCount := ∑ i, G.topRow i
private def internalLow := ∑ i, G.weight i * G.loss i

private structure PathRows (G : BookGraph (4*m+13) m (m+6)) : Prop extends SplitRows G where
  hm : m = 9
  three : G.T p = -3
  pos : ∀ i, G.x p i = 0 → G.w i ≠ 0

namespace PathRows
variable {G : BookGraph (4*m+13) m (m+6)} (P : PathRows G)
include P

private lemma sy : ∑ i, G.weight i = 3 := by rw [SplitRows.wt,P.three]; decide
private lemma wt (i) : G.w i = 2*G.weight i+2*G.countLow i := by
  linarith only [(P.toSplitRows.rows i).2.1,P.three]
private lemma deg (i) : G.deg i = 23-G.weight i := by
  rw [(P.toSplitRows.rows i).1]; have := P.hm; omega
private lemma low (i) (x : G.weight i = 1) :
    G.w i = 4 ∧ G.countLow i = 1 ∨ G.w i = 6 ∧ G.countLow i = 2 := by
  have a := G.three_low_nonisolated (.inr (.inl P.hm)) P.three P.pos i
    (by unfold weight at x; omega)
  have := G.count_bound P.toSplitRows P.three i; have := P.wt i; omega
private lemma norm (i) (x : G.weight i = 0) :
    G.w i = 2 ∧ G.countLow i = 1 ∨ G.w i = 4 ∧ G.countLow i = 2 ∨
    G.w i = 6 ∧ G.countLow i = 3 := by
  have := G.count_bound P.toSplitRows P.three i
  have := P.pos i (by unfold weight at x; omega)
  have := G.w_nonneg i; have := P.wt i; omega
private lemma sc : ∑ i, G.centre i = 1 := by
  have e := evenDouble (fun i j => G.weight i * (G.A i j * G.weight j))
    (fun i j => by rw [G.symm j i]; ring) (fun i => by simp [G.loopless])
  have t (i) : ∑ j, G.weight i * (G.A i j * G.weight j) = G.weight i + G.centre i := by
    rw [← mul_sum]
    change G.weight i*G.countLow i = _
    rcases P.toSplitRows.binary i with x|x
    · rcases P.low i x with ⟨w,c⟩|⟨w,c⟩ <;> norm_num [centre,x,w,c]
    simp [centre,x]
  simp only [t,sum_add_distrib,P.sy] at e
  have b (i) (_ : i ∈ univ) : G.centre i ≤ G.weight i := by
    unfold centre; have := P.toSplitRows.binary i; split <;> omega
  have u := sum_le_sum b
  rw [P.sy] at u
  have nn : 0 ≤ ∑ i, G.centre i := sum_nonneg fun _ _ => by unfold centre; split <;> decide
  have := Int.even_iff.mp e
  by_contra! h
  have eq (i) := equal_terms b (by rw [P.sy]; omega) (mem_univ i)
  apply G.triangle_exclusion P.hm P.three P.pos
  intro i x
  have a := eq i
  simpa [centre,weight,x] using a

private lemma bits (i) :
    0 ≤ G.centre i ∧ G.centre i ≤ G.weight i ∧
    0 ≤ G.middle i ∧ 0 ≤ G.topRow i ∧ G.weight i + G.middle i + G.topRow i ≤ 1 ∧
    G.countLow i = 1+G.centre i+G.middle i+2*G.topRow i ∧
    (G.topRow i = 1 ↔ G.countLow i = 3) ∧ (G.topRow i = 1 ∨ G.topRow i = 0) ∧
    (G.middle i = 1 ∨ G.middle i = 0) := by
  rcases P.toSplitRows.binary i with x|x
  · rcases P.low i x with ⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]
  rcases P.norm i x with ⟨w,t⟩|⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]

private lemma st : ∑ i, G.weight i*G.countLow i = 4 := by
  have a (i) : G.weight i*G.countLow i = G.weight i+G.centre i := by
    rcases P.toSplitRows.binary i with x|x <;> rw [x] <;> have := P.bits i <;> omega
  rw [sum_congr rfl (fun i _ => a i),sum_add_distrib,P.sy,P.sc]; decide

private lemma sm : ∑ i, G.middle i = 16-2*G.topCount := by
  have e := G.exchange G.weight (fun _ => 1)
  have a (i) : G.weight i * G.neighbours (fun _ => 1) i = 22*G.weight i := by
    rw [show G.neighbours (fun _ => 1) i = G.deg i by simp [neighbours,BookGraph.deg],P.deg]
    rcases P.toSplitRows.binary i with x|x <;> rw [x] <;> decide
  have t (i) := (P.bits i).2.2.2.2.2.1
  simp only [a,one_mul,← mul_sum,P.sy] at e
  change _ = ∑ i, G.countLow i at e
  simp only [t,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    P.sc,← mul_sum] at e
  have := P.hm
  unfold topCount; omega

private lemma balance : G.internalLow = 20-2*G.topCount := by
  have l (i) : G.weight i * G.neighbours G.w i =
      88*G.weight i - 4*(G.weight i*G.countLow i) - 2*(G.weight i*G.loss i) := by
    rcases P.toSplitRows.binary i with x|x
    · have a := (P.toSplitRows.rows i).2.2
      rw [x] at a ⊢
      linarith only [a,P.wt i,x,P.three,show (m:ℤ)=9 by have := P.hm; omega]
    simp [x]
  have r (i) : G.w i * G.countLow i =
      2+2*G.weight i+8*G.centre i+6*G.middle i+16*G.topRow i := by
    rcases P.toSplitRows.binary i with x|x
    · rcases P.low i x with ⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]
    rcases P.norm i x with ⟨w,t⟩|⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]
  have a := SplitRows.symmetric (G := G) G.w
  simp only [l,r,sum_sub_distrib,sum_add_distrib,← mul_sum,P.sy,P.sc,P.sm,P.st,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  change _ - 2*G.internalLow = _ + 16*G.topCount at a
  have := P.hm; omega

private lemma normalAction (i) (x : G.weight i = 0) :
    G.neighbours G.centre i + G.neighbours G.middle i + 2*G.neighbours G.topRow i =
      13-4*G.countLow i-G.loss i := by
  have e (j) : G.A i j*G.w j = 2*G.A i j + 2*(G.A i j*G.weight j) +
      2*(G.A i j*G.centre j)+2*(G.A i j*G.middle j)+4*(G.A i j*G.topRow j) := by
    rw [P.wt,(P.bits j).2.2.2.2.2.1]; ring
  have a : G.neighbours G.w i = 2*G.deg i + 2*G.countLow i +
      2*G.neighbours G.centre i + 2*G.neighbours G.middle i + 4*G.neighbours G.topRow i := by
    simp only [neighbours,e,sum_add_distrib,← mul_sum,BookGraph.deg,countLow]
  have b := (P.toSplitRows.rows i).2.2
  rw [x] at b
  linarith only [a,b,P.wt i,x,P.deg i,P.three,show (m:ℤ)=9 by have := P.hm; omega]

private lemma ac (i) : 0 ≤ G.neighbours G.centre i ∧ G.neighbours G.centre i ≤ 1 :=
  ⟨sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (P.bits j).1,
   (sum_le_sum (s := univ) fun j _ => mul_le_of_le_one_left (P.bits j).1
     (by have := G.zero_one i j; omega)).trans P.sc.le⟩

private lemma am (i) : 0 ≤ G.neighbours G.middle i :=
  sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (by have := P.bits j; omega)

private lemma ah (i) : 0 ≤ G.neighbours G.topRow i :=
  sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (by have := P.bits j; omega)

private lemma top (i) (h : G.topRow i = 1) :
    G.weight i = 0 ∧ G.loss i = 0 ∧ G.neighbours G.topRow i = 0 ∧ G.neighbours G.middle i = 0 ∧
    ∀ j, G.weight j = 1 → G.A i j = 1 := by
  have b := P.bits i
  have x : G.weight i = 0 := by omega
  have c : G.countLow i = 3 := by omega
  have full (j) (y : G.weight j = 1) : G.A i j = 1 := by
    have e := equal_terms (s := univ) (f := fun k => G.A i k*G.weight k)
      (g := G.weight) (fun k _ => mul_le_of_le_one_left
        (by have := P.bits k; omega) (by have := G.zero_one i k; omega))
      (show (∑ k, G.weight k) ≤ G.countLow i by rw [P.sy,c]) (mem_univ j)
    rw [y] at e; omega
  have a : G.neighbours G.centre i = 1 := by
    rw [← P.sc]
    refine sum_congr rfl fun j _ => ?_
    by_cases z : G.centre j = 0
    · rw [z,mul_zero]
    rw [full j (by have := P.bits j; omega),one_mul]
  have := P.normalAction i x; have := P.am i; have := P.ah i; have := P.toSplitRows.lossBounds i
  exact ⟨x,by omega,by omega,by omega,full⟩

private lemma factored (i) :
    G.neighbours G.topRow i ≤ G.topCount*G.weight i +
        4*(1-G.weight i-G.middle i-G.topRow i) ∧
    G.topCount^2*G.weight i + 7*(G.neighbours G.topRow i - G.topCount*G.weight i) -
        12*(1-G.weight i-G.middle i-G.topRow i) ≤ G.neighbours G.topRow i^2 ∧
    (G.middle i = 1 → G.neighbours G.topRow i = 0) := by
  have b := P.bits i
  rcases P.toSplitRows.binary i with x|x
  · have eq : G.neighbours G.topRow i = G.topCount := by
      refine sum_congr rfl fun j _ => ?_
      rcases (P.bits j).2.2.2.2.2.2.2.1 with h|h
      · rw [G.symm,(P.top j h).2.2.2.2 i x,one_mul]
      rw [h,mul_zero]
    rw [eq,x,show G.middle i = 0 by omega,show G.topRow i = 0 by omega]
    simp
  have sm (h : G.middle i = 1) : G.neighbours G.topRow i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rcases (P.bits j).2.2.2.2.2.2.2.1 with t|t
    · have a : G.A j i*G.middle i ≤ G.neighbours G.middle j :=
        single_le_sum (s := univ) (f := fun k => G.A j k*G.middle k)
          (fun k _ => mul_nonneg (G.a0 _ _) (by have := P.bits k; omega)) (mem_univ i)
      rw [(P.top j t).2.2.2.1,h,G.symm] at a
      rw [show G.A i j = 0 by have := G.a0 i j; omega,zero_mul]
    rw [t,mul_zero]
  refine ⟨?_,?_,sm⟩
  · have := P.normalAction i x; have := P.toSplitRows.lossBounds i
    have := P.ac i; have := P.am i
    have := P.norm i x
    have a (h : G.topRow i = 1) := (P.top i h).2.2.1
    rw [x]; omega
  by_cases z : G.middle i = 1
  · rw [x,z,sm z,show G.topRow i = 0 by omega]; simp
  by_cases h : G.topRow i = 1
  · rw [x,h,(P.top i h).2.2.1,show G.middle i = 0 by omega]; simp
  rw [x,show G.topRow i = 0 by omega,show G.middle i = 0 by omega]
  rcases show G.neighbours G.topRow i ≤ 3 ∨ 4 ≤ G.neighbours G.topRow i by omega with a|a <;>
    nlinarith

private lemma projection (i) (x : G.weight i = 0) :
    G.neighbours G.loss i = G.deficitAction G.countLow i +
      10-6*G.countLow i-G.loss i := by
  have a := G.projected G.weight i x (fun _ t => t) (fun j => (P.toSplitRows.binary j).symm)
  change G.neighbours G.loss i - G.deficitAction G.countLow i =
    ((∑ k, G.weight k) * (2-G.countLow i) + ∑ k, G.weight k * G.countLow k) -
    3*G.countLow i - G.loss i at a
  rw [P.sy,P.st] at a
  linarith

private lemma topDeficit (i) (h : G.topRow i = 1) :
    G.internalLow ≤ 10 ∧ G.internalLow-4 ≤ G.deficitAction G.topRow i := by
  obtain ⟨x,l,_,_,full⟩ := P.top i h
  have lower : G.internalLow ≤ G.neighbours G.loss i := by
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (P.toSplitRows.lossBounds j).1
    rcases P.toSplitRows.binary j with y|y
    · rw [full j y,y]
    rw [y]; exact G.a0 _ _
  have bound : G.deficitAction G.countLow i ≤ 2*G.w i + G.deficitAction G.topRow i := by
    unfold deficitAction w; rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have c : G.countLow j ≤ 2+G.topRow j := by have := P.bits j; omega
    linarith only [mul_le_mul_of_nonneg_left c (G.E_nonneg i j)]
  have up : G.deficitAction G.topRow i ≤ G.w i :=
    sum_le_sum fun j _ => mul_le_of_le_one_right (G.E_nonneg i j) (by have := P.bits j; omega)
  have := P.projection i x
  have := P.bits i
  have := P.wt i
  omega

private lemma topNumber : G.topCount = 7 := by
  have sum : ∑ i, G.neighbours G.topRow i = 23*G.topCount := by
    have a := G.exchange (fun _ => 1) G.topRow
    have e (i) : G.topRow i*G.neighbours (fun _ => 1) i = 23*G.topRow i := by
      rw [show G.neighbours (fun _ => 1) i = G.deg i by simp [neighbours,BookGraph.deg],P.deg]
      rcases (P.bits i).2.2.2.2.2.2.2.1 with h|h
      · rw [(P.top i h).1]; ring
      rw [h]; ring
    simp only [one_mul,e,← mul_sum] at a
    exact a
  have topSum : ∑ i, G.topRow i = G.topCount := rfl
  have hi := sum_le_sum (s := univ) fun i _ => (P.factored i).1
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,P.sy,P.sm,topSum,sum] at hi
  have mm := P.hm
  have upper : G.topCount ≤ 7 := by omega
  have nonzero : G.topCount ≠ 0 := by
    intro z
    have cap (i) (_ : i ∈ univ) : G.weight i * G.loss i ≤ G.weight i * G.w i :=
      mul_le_mul_of_nonneg_left (P.toSplitRows.lossBounds i).2 (by have := P.bits i; omega)
    have t (i) : G.weight i * G.w i = 4*G.weight i+2*G.centre i := by
      rcases P.toSplitRows.binary i with x|x
      · rcases P.low i x with ⟨a,_⟩|⟨a,_⟩ <;> norm_num [x,a,centre]
      simp [centre,x]
    have a := sum_le_sum cap
    simp only [t,sum_add_distrib,← mul_sum,P.sy,P.sc] at a
    change G.internalLow ≤ _ at a
    have := P.balance
    omega
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.topRow i ≠ 0 from nonzero)
  have lb := (P.topDeficit i (by have := P.bits i; omega)).1
  have middle := P.balance
  have b (j) (_ : j ∈ univ) : G.topRow j * G.neighbours (G.neighbours G.topRow) j ≤
      (15*G.topCount-6)*G.topRow j := by
    rcases (P.bits j).2.2.2.2.2.2.2.1 with h|h
    · have a := G.secondAction G.topRow 0 (fun k v => by have := P.bits k; omega) j
      obtain ⟨x,_,u,_⟩ := P.top j h
      rw [topSum,h,x,u,show (m:ℤ)=9 by omega] at a
      rw [h]
      have := (P.topDeficit j h).2
      linarith only [a,this,middle]
    rw [h]; simp
  have lower := sum_le_sum (s := univ) fun j _ => (P.factored j).2.1
  have u := sum_le_sum b
  rw [G.exchange,← mul_sum,topSum] at u
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,P.sy,P.sm,topSum,sum,pow_two] at lower
  have he : G.topCount = 5 ∨ G.topCount = 6 ∨ G.topCount = 7 := by omega
  rcases he with a|a|a <;> rw [a] at lower <;> rw [a] at u <;> omega

private lemma impossible : False := by
  have sm : ∑ i, G.middle i = 2 := by rw [P.sm,P.topNumber]; decide
  have inside : ∑ i, G.weight i * G.loss i = 6 := by
    change G.internalLow = _
    rw [P.balance,P.topNumber]; decide
  have cap (i) (x : G.weight i = 1) : G.loss i ≤ 3 := by
    have pt (j) (_ : j ∈ univ) :
        G.E i j*G.weight j + (if i = j then G.loss j else 0) ≤ G.weight j*G.loss j := by
      by_cases ne : i = j
      · subst j; simp [x,G.ed]
      have a : G.E j i*G.weight i ≤ G.loss j :=
        single_le_sum (s := univ) (f := fun k => G.E j k*G.weight k)
          (fun k _ => mul_nonneg (G.E_nonneg _ _) (by have := P.bits k; omega)) (mem_univ i)
      rw [G.E_symm,x,mul_one] at a
      rw [if_neg ne,add_zero,mul_comm (G.weight j)]
      exact mul_le_mul_of_nonneg_right a (by have := P.bits j; omega)
    have t := sum_le_sum pt
    rw [sum_add_distrib,inside,sum_ite_eq,if_pos (mem_univ i)] at t
    change G.loss i + G.loss i ≤ 6 at t; omega
  have mid (i) (h : G.middle i = 1) :
      G.weight i = 0 ∧ G.countLow i = 2 ∧ G.w i = 4 ∧
      4-G.loss i ≤ G.neighbours G.middle i ∧ 3 ≤ G.loss i := by
    have b := P.bits i
    have x : G.weight i = 0 := by omega
    have ac := P.ac i
    have a := P.normalAction i x
    have ah := (P.factored i).2.2 h
    have t (j) (_ : j ∈ univ) :
        G.A i j*G.middle j+(if i = j then 1 else 0) ≤ G.middle j := by
      by_cases ne : i = j
      · subst j; simp [h,G.loopless]
      rw [if_neg ne,add_zero]
      exact mul_le_of_le_one_left (by have := P.bits j; omega) (by have := G.zero_one i j; omega)
    have u := sum_le_sum t
    rw [sm,sum_add_distrib,sum_ite_eq,if_pos (mem_univ i)] at u
    change G.neighbours G.middle i + 1 ≤ 2 at u
    have := P.wt i
    omega
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.middle i ≠ 0 by omega)
  obtain ⟨x,c,w,b,_⟩ := mid i (by have := P.bits i; omega)
  have pt (j) (_ : j ∈ univ) :
      G.weight j*G.loss j - 3*G.weight j + 3*(G.A i j*G.weight j) +
      3*(G.A i j*G.middle j) ≤ G.A i j*G.loss j := by
    have h := P.bits j
    rcases P.toSplitRows.binary j with y|y
    · have l := cap j y
      rw [y,show G.middle j = 0 by omega]
      rcases G.zero_one i j with u|u <;> rw [u] <;> omega
    rw [y]
    have := P.toSplitRows.lossBounds j
    have := mid j
    rcases G.zero_one i j with u|u <;> rw [u] <;> omega
  have l := sum_le_sum pt
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,inside,P.sy] at l
  change 6-3*3+3*G.countLow i+3*G.neighbours G.middle i ≤ G.neighbours G.loss i at l
  have ub : G.deficitAction G.countLow i ≤ 3*G.w i - G.loss i := by
    unfold deficitAction BookGraph.w loss
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    linarith only [mul_le_mul_of_nonneg_left (G.count_bound P.toSplitRows P.three j) (G.E_nonneg i j)]
  have := P.projection i x
  have := P.toSplitRows.lossBounds i
  omega
end PathRows

theorem forty_nine_clean (hm : m = 9) : ∃ i, G.x p i = 0 ∧ G.w i = 0 := by
  by_contra! floor
  obtain ⟨two,t,_⟩ := G.two_degrees_of_positive_rows (by omega) floor
  rcases t with h|h|h
  · exact PathRows.impossible (G := G) ⟨⟨two⟩,hm,h,floor⟩
  · exact G.forty_nine_five_exclusion hm h floor
  exact G.forty_nine_seven_exclusion hm h floor

end FortyNine

-- With loss five at order 57 the five low rows have weights
-- eight, eight, eight, six, six. Exactly eight normal rows have weight four.
set_option maxHeartbeats 2600000 in
theorem fifty_seven_five_shape (hm : m = 11) (t : G.T p = -5)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    (∀ i, (G.x p i = -1 ∧ (G.w i = 6 ∨ G.w i = 8)) ∨
      (G.x p i = 0 ∧ (G.w i = 2 ∨ G.w i = 4))) ∧
    #{i | G.w i = 8} = 3 ∧ #{i | G.w i = 4} = 8 ∧
    ∑ i, G.x p i*G.R p i = 22 := by
  have C : SplitRows G := ⟨(G.two_degrees_of_positive_rows (by omega) floor).1⟩
  have shape := (G.five_profile (.inr hm) t floor).2
  let k := fun i => if G.w i = 8 then (1:ℤ) else 0
  let h := fun i => if G.w i = 4 then (1:ℤ) else 0
  let f := fun i => k i + h i
  let q := ∑ i, k i
  have sy : ∑ i, G.weight i = 5 := by rw [SplitRows.wt,t]; decide
  have r (i) : G.countLow i = 2+G.weight i+f i ∧
      G.w i = 2+4*G.weight i+2*f i ∧ 0 ≤ k i ∧ k i ≤ G.weight i ∧
      0 ≤ h i ∧ 0 ≤ f i := by
    have := (C.rows i).2.1
    unfold f k h
    rcases shape i with ⟨x,w|w⟩|⟨x,w|w⟩ <;> rw [w] <;> norm_num <;> omega
  have sf : ∑ i, f i = 11 := by
    have b := C.total
    simp only [W,fun i => (r i).2.1,sum_add_distrib,← mul_sum,sy,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at b
    omega
  have bound : q ≤ 5 :=
    (sum_le_sum (s := univ) (fun i _ => (r i).2.2.2.1)).trans sy.le
  have sh : ∑ i, h i = 11-q := by
    unfold f at sf
    rw [sum_add_distrib] at sf; unfold q; omega
  have act (i) : G.neighbours G.w i =
      2*G.deg i+4*G.countLow i+2*G.neighbours f i := by
    have pt (j) : G.A i j*G.w j = 2*G.A i j+4*(G.A i j*G.weight j)+2*(G.A i j*f j) := by
      rw [(r j).2.1]; ring
    simp only [neighbours,pt,sum_add_distrib,← mul_sum,deg,countLow]
  have low (i) : G.weight i * G.neighbours f i =
      14*G.weight i - 4*k i - G.weight i*G.loss i := by
    obtain ⟨d,w,a⟩ := C.rows i
    have kf : G.weight i = 1 → f i = k i := by
      intro x
      have z : h i = 0 := if_neg (by have := shape i; omega)
      simp [f,z]
    rcases C.binary i with x|x
    · have c := (r i).1
      rw [kf x] at c
      rw [x] at d w a ⊢
      linarith only [c,x,d,w,a,act i,t,show (m:ℤ) = 11 by omega]
    rw [x,show k i = 0 by have := r i; omega]; ring
  have prod (i) : f i * G.countLow i = 3*f i+k i := by
    have b := (r i).1
    unfold f at b ⊢
    rcases shape i with ⟨x,w|w⟩|⟨x,w|w⟩ <;> simp only [h,k,w] at b ⊢ <;> norm_num at b ⊢ <;> omega
  have mass : (∑ i, G.weight i*G.loss i) = 37-5*q := by
    have b := SplitRows.symmetric (G := G) f
    simp only [low,prod,sum_sub_distrib,sum_add_distrib,← mul_sum,sy,sf] at b
    unfold q; omega
  have st : ∑ i, G.weight i*G.countLow i = 15+q := by
    have e (i) : G.weight i*G.countLow i = 3*G.weight i + k i := by
      rw [(r i).1]
      unfold f k h
      rcases shape i with ⟨x,w|w⟩|⟨x,w|w⟩ <;> rw [w,x] <;> decide
    simp only [e,sum_add_distrib,← mul_sum,sy,q]; norm_num
  have odd : (15+q)%2 = 0 := by
    have b := evenDouble (fun i j => G.weight i*(G.A i j*G.weight j))
      (fun i j => by rw [G.symm j i]; ring) (fun i => by simp [G.loopless])
    simp only [← mul_sum] at b
    exact Int.even_iff.mp (st ▸ (show Even (∑ i, G.weight i*G.countLow i) from b))
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, h i ≠ 0 by omega)
  have wi : G.w i = 4 := by unfold h at nz; split at nz <;> omega
  have xi : G.weight i = 0 := by have := shape i; omega
  have ci : G.countLow i = 3 := by have := (C.rows i).2.1; omega
  have af : G.neighbours f i = 1-G.loss i := by
    obtain ⟨d,w,a⟩ := C.rows i
    rw [xi] at a
    linarith only [d,a,act i,ci,wi,xi,t,show (m:ℤ)=11 by omega]
  have upper : q ≤ 3 := by
    have pt (j) (_ : j ∈ univ) : G.A i j*G.weight j ≤
        G.weight j-k j+G.A i j*f j := by
      have := r j
      have z : f j = k j + h j := rfl
      rcases G.zero_one i j with u|u <;> rw [u] <;> omega
    have a := sum_le_sum pt
    rw [sum_add_distrib,sum_sub_distrib,sy] at a
    change G.countLow i ≤ 5-q+G.neighbours f i at a
    have := C.lossBounds i; omega
  have cap (j) (_ : j ∈ univ) : G.weight j*G.loss j ≤ 6*G.weight j+2*k j := by
    have := C.lossBounds j
    rcases shape j with ⟨x,w|w⟩|⟨x,w|w⟩ <;> rw [x] <;> simp [k,w] <;> omega
  have qm : q = 3 := by
    have s := sum_le_sum cap
    rw [sum_add_distrib,← mul_sum,← mul_sum,sy,mass] at s
    change _ ≤ 6*5+2*q at s
    by_contra no
    have q1 : q = 1 := by omega
    have l (j) : 6*G.weight j ≤ G.loss j := by
      have a := equal_terms cap (by
        rw [sum_add_distrib,← mul_sum,← mul_sum,sy,mass]
        change 6*5+2*q ≤ _; omega) (mem_univ j)
      have := C.lossBounds j; have := r j
      rcases C.binary j with x|x <;> rw [x] at a ⊢ <;> omega
    have lo : 6*G.countLow i ≤ G.neighbours G.loss i := by
      unfold countLow; rw [mul_sum]
      exact sum_le_sum fun j _ => by linarith only [mul_le_mul_of_nonneg_left (l j) (G.a0 i j)]
    have hi : G.deficitAction G.countLow i ≤ 3*G.w i+G.loss i := by
      unfold deficitAction w loss
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have b : G.countLow j ≤ 3+G.weight j := by have := (C.rows j).2.1; have := shape j; omega
      linarith only [mul_le_mul_of_nonneg_left b (G.E_nonneg i j)]
    have a := G.projected G.weight i xi (fun _ x => x) (fun j => (C.binary j).symm)
    change G.neighbours G.loss i - G.deficitAction G.countLow i =
      ((∑ k, G.weight k) * (2-G.countLow i) + ∑ k, G.weight k * G.countLow k) -
      3*G.countLow i - G.loss i at a
    rw [sy,st,ci] at a
    omega
  refine ⟨fun j => by have := shape j; unfold weight at this; omega,?_,?_,?_⟩
  · simp [q,k] at qm; omega
  · simp [h,qm] at sh; omega
  have e (j) : G.x p j*G.R p j = G.weight j*G.loss j := by simp [weight,loss,R]
  simp only [e,mass,qm]; decide


/-- A zero row bisects every normal deficit row, so a normal row
of mass two has two distinct neighbours in the deficit graph. -/
theorem clean_normal_capacity (c : V) (x : G.x p c = 0) (z : G.w c = 0)
    (i : V) (xi : G.x p i = 0) :
    2*(∑ j, G.A c j * G.E i j) = G.w i ∧ ∀ j, 2*G.E i j ≤ G.w i := by
  have eq : 2*(∑ j, G.A c j * G.E i j) = G.w i := by
    simpa [xi] using G.clean_neighbourhood c x z i
  refine ⟨eq,fun j => ?_⟩
  have left := single_le_sum (s := univ) (f := fun k => G.A c k * G.E i k)
    (fun k _ => mul_nonneg (G.a0 _ _) (G.E_nonneg _ _)) (mem_univ j)
  have right := single_le_sum (s := univ) (f := fun k => G.E i k-G.A c k * G.E i k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg _ _)
      (by have := G.zero_one c k; omega))) (mem_univ j)
  rw [sum_sub_distrib] at right
  change _ ≤ G.w i - _ at right
  rcases G.zero_one c j with u|u <;> rw [u] at left right <;> linarith only [left,right,eq]

theorem odd_gap_six_reduction (size : m = 7 ∨ m = 9 ∨ m = 11) :
    (∀ i, -2 ≤ G.x p i ∧ G.x p i ≤ 0) ∧
    ((∃ c, G.x p c = 0 ∧ G.w c = 0 ∧
       ∀ i, G.x p i = 0 → ∀ j, 2*G.E i j ≤ G.w i) ∨
      (m = 11 ∧ (∀ i, G.w i ≥ 2) ∧ (∀ i, G.x p i = -1 ∨ G.x p i = 0) ∧
        ((G.T p = -3 ∧ ∀ i, G.x p i = -1 → 4 ≤ G.w i) ∨
         (G.T p = -5 ∧ #{i | G.w i = 8} = 3 ∧ #{i | G.w i = 4} = 8 ∧
           ∑ i, G.x p i*G.R p i = 22)))) := by
  have ord : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have a := G.gap6_odd_reduction ord
  refine ⟨fun i => ⟨G.degree_floor_nonsquare (by omega) i,(a.1 i).2⟩,?_⟩
  by_cases clean : ∃ c, G.x p c = 0 ∧ G.w c = 0
  · obtain ⟨c,x,z⟩ := clean
    exact .inl ⟨c,x,z,fun i xi => (G.clean_normal_capacity c x z i xi).2⟩
  have floor (i) (x : G.x p i = 0) : G.w i ≠ 0 := fun z => clean ⟨i,x,z⟩
  have hm : m = 11 := by
    rcases size with h|h|h
    · exact (clean (G.forty_one_clean h)).elim
    · exact (clean (G.forty_nine_clean h)).elim
    exact h
  obtain ⟨two,cases,_⟩ := G.two_degrees_of_positive_rows ord floor
  refine .inr ⟨hm,?_,two,?_⟩
  · intro i
    rcases two i with x|x
    · exact a.2.2.2.2.1 i x
    have := floor i x; have := G.w_nonneg i
    have := (G.gap6_odd_deficit_parity (by rw [hm]; decide) i).1
    omega
  rcases cases with t|t|t
  · exact .inl ⟨t,G.three_low_nonisolated size t floor⟩
  · exact .inr ⟨t,(G.fifty_seven_five_shape hm t floor).2⟩
  exact (G.fifty_seven_seven_exclusion hm t floor).elim

#print axioms OddCycles.cycle_trace
#print axioms gap6_bordered_equations
#print axioms gap6_cycle_bound
#print axioms three_isolated_forces_independent
#print axioms three_low_nonisolated
#print axioms forty_nine_seven_exclusion
#print axioms fifty_seven_seven_exclusion
#print axioms forty_one_clean
#print axioms gap6_row_consistency
#print axioms five_row_obstructions
#print axioms three_independent_clean
#print axioms forty_nine_five_exclusion
#print axioms forty_nine_clean
#print axioms fifty_seven_five_shape
#print axioms clean_normal_capacity
#print axioms odd_gap_six_reduction
#print axioms three_normal_counts
#print axioms clean_neighbourhood
#print axioms three_clean_internal

end UniversalCompass.BookGraph
