import OddGap6Closures

open Finset
namespace UniversalCompass.BookGraph

set_option maxHeartbeats 1200000
variable {m : ℕ} (G : BookGraph (4*m+13) m (m+6))
local notation "V" => Fin (4*m+13)
local notation "p" => (2*(m : ℤ)+5)
local notation "vN" => (4*(m : ℤ)+13)

private def low (i : V) := -G.x p i
private def act (f : V → ℤ) (i : V) := ∑ j, G.A i j * f j
private def mass (f : V → ℤ) (i : V) := ∑ j, G.E i j * f j
private def q := G.act G.low
private def loss := G.mass G.low
private def seen (i j : V) := G.act (G.E i) j
private def red (i : V) := G.seen i i

private lemma an (i j : V) : 0 ≤ G.A i j := by have := G.zero_one i j; omega

private lemma av (f : V → ℤ) (h : ∀ i, 0 ≤ f i) (i : V) :
    0 ≤ G.act f i ∧ G.act f i ≤ ∑ j, f j :=
  ⟨sum_nonneg fun j _ => mul_nonneg (G.an _ _) (h j),
   sum_le_sum fun j _ => mul_le_of_le_one_left (h j) (by have := G.zero_one i j; omega)⟩

private lemma swap (f g : V → ℤ) : ∑ i, f i * G.act g i = ∑ i, g i * G.act f i := by
  simp only [act,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i]; ring

private lemma sat {f g : V → ℤ} (le : ∀ i, f i ≤ g i) (eq : ∑ i, g i ≤ ∑ i, f i)
    (j : V) : f j = g j := by
  have a := single_le_sum (s := univ) (f := fun i => g i - f i)
    (fun i _ => sub_nonneg.mpr (le i)) (mem_univ j)
  rw [sum_sub_distrib] at a
  have := le j
  omega

private lemma constants :
    G.bC p = m+4 ∧ G.aC p = 5 ∧ G.hC p = m+1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

private lemma degree (i : V) : G.deg i = p-G.low i := by unfold low x; ring
private lemma low_sum : ∑ i, G.low i = -G.T p := by simp [low,T]
private lemma count_eq (i : V) : G.q i = -G.S p i := by simp [q,act,low,S]
private lemma loss_eq (i : V) : G.loss i = -G.R p i := by simp [loss,mass,low,R]

private lemma row (i : V) : G.w i = 3+G.T p+3*G.low i-G.low i^2+2*G.q i := by
  rw [G.compass_row p,(G.constants).2.2.2.1,(G.constants).2.2.2.2,G.count_eq]
  unfold low
  ring

private lemma twice (f : V → ℤ) (a : ℤ) (hf : ∀ j, f j ≠ 0 → G.low j = a) (i : V) :
    G.act (G.act f) i = (m+4-G.low i-a)*(∑ j, f j) -
      (5-G.low i-a)*G.act f i + (m+1+G.low i)*f i - G.mass f i := by
  have t (j) : G.A2 i j*f j =
      (m+4-G.low i-a)*f j - (5-G.low i-a)*(G.A i j*f j) +
      (if i = j then (m+1+G.low i)*f j else 0) - G.E i j*f j := by
    by_cases h : f j = 0
    · simp [h]
    rw [← hf j h,G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1]
    unfold low
    split_ifs <;> ring
  have e : G.act (G.act f) i = ∑ j, G.A2 i j * f j := by
    simp only [act,A2,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,
    act,mass]

private lemma cross (i j : V) (x : G.low i = 1) (y : G.low j = 0) :
    G.seen j i = G.seen i j + G.q j - G.q i + 3*G.A i j + G.E i j - 2 := by
  have ne : i ≠ j := by rintro rfl; omega
  have a := G.commutator_eq p i j
  have h : G.x p i = -1 := by unfold low at x; omega
  have u : G.x p j = 0 := by unfold low at y; omega
  rw [sum_sub_distrib,G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1,
    h,u,if_neg ne] at a
  simp_rw [fun k => G.E_symm k j,fun k => G.symm k j,fun k => mul_comm (G.E i k) (G.A j k)] at a
  rw [G.count_eq,G.count_eq,G.symm i j,G.E_symm i j]
  unfold seen act
  linarith only [a]

private lemma row_bound (i j : V) : 0 ≤ G.seen i j ∧ G.seen i j ≤ G.w i :=
  G.av (G.E i) (G.E_nonneg i) j

private lemma color (odd : Odd m) (i : V) : G.red i % 2 = 0 :=
  (G.gap6_odd_deficit_parity odd i).2.1

private structure Triple (G : BookGraph (4*m+13) m (m+6)) : Prop where
  size : m = 7 ∨ m = 9 ∨ m = 11
  three : G.T p = -3
  clean : ∃ c, G.x p c = 0 ∧ G.w c = 0

namespace Triple
variable {G : BookGraph (4*m+13) m (m+6)} (H : Triple G)
include H

private lemma odd : Odd m := by rcases H.size with h|h|h <;> rw [h] <;> decide

private lemma bit (i : V) : G.low i = 0 ∨ G.low i = 1 := by
  have size := H.size
  have := G.three_two_degrees (by omega) H.three i
  unfold low; omega

private lemma nn (i : V) : 0 ≤ G.low i := by have := H.bit i; omega

private lemma total : ∑ i, G.low i = 3 := by rw [G.low_sum,H.three]; decide

private lemma wt (i : V) : G.w i = 2*G.low i + 2*G.q i := by
  rw [G.row,H.three]
  rcases H.bit i with h|h <;> rw [h] <;> ring

private lemma count (i : V) : 0 ≤ G.q i ∧ G.q i ≤ 3 := by
  have h := G.av G.low H.nn i
  rw [H.total] at h
  exact h

private lemma misses (i j : V) (y : G.low j = 1) : G.q i ≤ 2+G.A i j := by
  have t := single_le_sum (s := univ) (f := fun k => G.low k - G.A i k*G.low k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (H.nn k)
      (by have := G.zero_one i k; omega))) (mem_univ j)
  rw [sum_sub_distrib,H.total,y,mul_one] at t
  change _ ≤ 3-G.q i at t
  omega

private lemma loss_nonneg (i : V) : 0 ≤ G.loss i :=
  sum_nonneg (s := univ) fun j _ => mul_nonneg (G.E_nonneg i j) (H.nn j)

private lemma part (i j : V) (x : G.low i = 1) : G.E i j ≤ G.loss j := by
  have a := single_le_sum (s := univ) (f := fun k => G.E j k*G.low k)
    (fun k _ => mul_nonneg (G.E_nonneg j k) (H.nn k)) (mem_univ i)
  rw [x,mul_one,G.E_symm j i] at a
  exact a

private lemma internal (i : V) (x : G.low i = 1) : G.loss i ≤ G.q i := by
  obtain ⟨c,u,v⟩ := H.clean
  have t := (G.three_clean_internal H.size H.three c u v).1 i (by unfold low at x; omega)
  rw [G.loss_eq,G.count_eq]; omega

private lemma supported (i : V) (h : G.loss i ≠ 0) :
    ∃ k, G.low k = 1 ∧ 0 < G.E k i := by
  obtain ⟨k,_,e⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, G.E i j * G.low j) ≠ 0 from h)
  rcases H.bit k with u|u
  · simp [u] at e
  rw [u,mul_one,G.E_symm] at e
  exact ⟨k,u,by have := G.E_nonneg k i; omega⟩

end Triple

private structure Independent (G : BookGraph (4*m+13) m (m+6)) : Prop extends Triple G where
  isolated : ∀ i, G.low i = 1 → G.q i = 0

namespace Independent
variable {G : BookGraph (4*m+13) m (m+6)} (H : Independent G)
include H

private lemma base (i : V) (x : G.low i = 1) :
    G.w i = 2 ∧ G.loss i = 0 ∧ ∀ j, G.A i j + G.low j ≤ 1 := by
  have := H.isolated i x
  have := H.toTriple.wt i
  have := H.toTriple.internal i x
  have := H.toTriple.loss_nonneg i
  refine ⟨by omega,by omega,fun j => ?_⟩
  have t := single_le_sum (s := univ) (f := fun k => G.A i k*G.low k)
    (fun k _ => mul_nonneg (G.an _ _) (H.toTriple.nn k)) (mem_univ j)
  change _ ≤ G.q i at t
  rcases G.zero_one i j with u|u <;> rw [u] at t ⊢ <;> have := H.toTriple.bit j <;> omega

private lemma crossing (i j : V) (x : G.low i = 1) (y : G.low j = 0) (a : G.A i j = 1) :
    G.seen i j + G.E i j + G.loss j + 1 ≤ G.q j := by
  have t (k : V) (_ : k ∈ univ) :
      G.A i k * G.E j k + G.E j k * G.low k ≤ G.E j k := by
    linarith only [mul_le_mul_of_nonneg_left ((H.base i x).2.2 k) (G.E_nonneg j k)]
  have b := sum_le_sum t
  rw [sum_add_distrib] at b
  change G.seen j i + G.loss j ≤ G.w j at b
  have := H.toTriple.wt j
  have := G.cross i j x y
  have := H.isolated i x
  omega

private lemma positive (j : V) (l : 0 < G.loss j) :
    G.low j = 0 ∧ G.loss j = 1 ∧ 2 ≤ G.q j := by
  have y := (H.toTriple.bit j).resolve_right (fun x => by have := (H.base j x).2.1; omega)
  have w := H.toTriple.wt j
  obtain ⟨k,x,e⟩ := H.toTriple.supported j (by omega)
  have a : G.E k j ≤ G.w j := by
    rw [G.E_symm]
    exact single_le_sum (s := univ) (f := G.E j) (fun u _ => G.E_nonneg j u) (mem_univ k)
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, G.A j i*G.low i) ≠ 0 by change G.q j ≠ 0; omega)
  have z := H.toTriple.bit i
  have b := G.zero_one j i
  have ai : G.A i j = 1 := by rw [G.symm]; rcases b with u|u <;> simp [u] at nz ⊢
  have xi : G.low i = 1 := z.resolve_left (by intro h; simp [h] at nz)
  have t := H.crossing i j xi y ai
  have := G.E_nonneg i j
  have := (G.row_bound i j).1
  have := H.toTriple.misses j k x
  rw [G.symm j k] at this
  have u := H.crossing k j x y
  have := G.zero_one k j
  have := (G.row_bound k j).1
  omega

private lemma unit (i j : V) (x : G.low i = 1) :
    G.E i j = 0 ∨ (G.E i j = 1 ∧ G.low j = 0 ∧ G.loss j = 1 ∧ 2 ≤ G.q j) := by
  have := H.toTriple.part i j x
  have := G.E_nonneg i j
  by_cases z : G.E i j = 0
  · exact .inl z
  have := H.positive j (by omega)
  omega

-- The two expressions count the same cut from opposite sides.
private lemma cuts (i : V) (x : G.low i = 1) :
    (∑ j, G.A i j * (G.w j - G.seen j i)) = 3*G.red i ∧
    (∑ j, (1-G.A i j) * G.seen j i) = 3*G.red i := by
  have sq : G.Q p = 3 := by
    have e (k) : G.x p k ^ 2 = G.low k := by
      have := H.toTriple.bit k
      unfold low at *
      rcases this with z|z <;> nlinarith
    simp only [Q,e,H.toTriple.total]
  have e (j) : G.E i j ^ 2 = G.E i j := by
    have := H.unit i j x
    rcases this with t|⟨t,_⟩ <;> rw [t] <;> decide
  have z : G.x p i = -1 := by unfold low at x; omega
  have cut := (G.gap6_neighborhood_cut i).2.2
  simp only [z,sq,H.three,e, (show ∑ j, G.E i j = 2 from (H.base i x).1),
    (H.base i x).1] at cut
  have b (j : V) : (∑ k, G.A i k * G.E k j) = G.seen j i :=
    sum_congr rfl fun k _ => by rw [G.E_symm k j]
  simp only [b] at cut
  have a : ∑ j, G.A i j * (G.w j - G.seen j i) = 3*G.red i := by
    unfold red seen act
    unfold seen act at cut
    linarith only [cut]
  have sum : ∑ j, G.seen j i = ∑ j, G.A i j * G.w j := by
    unfold seen act w
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [G.E_symm]
  refine ⟨a,?_⟩
  simp only [mul_sub,sum_sub_distrib] at a
  simp only [sub_mul,one_mul,sum_sub_distrib,sum]
  exact a

private lemma full (i : V) (x : G.low i = 1) : G.red i = 2 := by
  have r : 0 ≤ G.red i ∧ G.red i ≤ G.w i := G.row_bound i i
  have par := G.color H.toTriple.odd i
  have w := (H.base i x).1
  by_contra z
  have rz : G.red i = 0 := by omega
  obtain ⟨j,_,e⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, G.E i j) ≠ 0 by
    change G.w i ≠ 0; omega)
  obtain ⟨ej,y,_,qj⟩ := (H.unit i j x).resolve_left e
  have t := single_le_sum (s := univ) (f := fun k => G.A i k * G.E i k)
    (fun k _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ j)
  change _ ≤ G.red i at t
  rw [ej,mul_one] at t
  have a : G.A i j = 0 := by have := G.an i j; omega
  have v := single_le_sum (s := univ) (f := fun k => (1-G.A i k) * G.seen k i)
    (fun k _ => mul_nonneg (by have := G.zero_one i k; omega) (G.row_bound k i).1) (mem_univ j)
  rw [(H.cuts i x).2,a,sub_zero,one_mul] at v
  have := G.cross i j x y
  have := H.isolated i x
  have := (G.row_bound i j).1
  omega

private lemma top (i j : V) (x : G.low i = 1) (e : G.E i j ≠ 0) :
    G.low j = 0 ∧ G.loss j = 1 ∧ G.q j = 3 ∧ G.seen i j = 0 ∧ G.A i j = 1 := by
  obtain ⟨ej,y,l,_⟩ := (H.unit i j x).resolve_left e
  have a := sat (f := fun k => G.A i k*G.E i k) (g := G.E i)
    (fun k => mul_le_of_le_one_left (G.E_nonneg i k) (by have := G.zero_one i k; omega))
    (show G.w i ≤ G.red i by rw [(H.base i x).1,H.full i x]) j
  rw [ej,mul_one] at a
  have := H.crossing i j x y a
  have := H.toTriple.count j
  have := (G.row_bound i j).1
  omega

private lemma triple (j : V) (l : 0 < G.loss j) :
    G.low j = 0 ∧ G.loss j = 1 ∧ G.q j = 3 ∧ ∀ i, G.low i = 1 → G.A i j = 1 := by
  obtain ⟨k,x,e⟩ := H.toTriple.supported j (by omega)
  obtain ⟨y,v,a,_⟩ := H.top k j x e.ne'
  refine ⟨y,v,a,fun i z => ?_⟩
  have t := H.toTriple.misses j i z
  rw [G.symm j i] at t
  have := G.zero_one i j; omega

private lemma all_seen (i j : V) (x : G.low i = 1) (y : G.low j = 1) : G.seen j i = 2 := by
  rw [← (H.base j y).1]
  unfold seen act w
  refine sum_congr rfl fun k _ => ?_
  by_cases z : G.E j k = 0
  · rw [z,mul_zero]
  have := H.toTriple.part j k y
  have := G.E_nonneg j k
  rw [(H.triple k (by omega)).2.2.2 i x,one_mul]

private lemma total_loss : ∑ j, G.loss j = 6 := by
  have e (i) : ∑ j, G.E j i*G.low i = 2*G.low i := by
    simp_rw [fun j => G.E_symm j i,← sum_mul]
    change G.w i * G.low i = _
    rcases H.toTriple.bit i with x|x
    · simp [x]
    rw [(H.base i x).1]
  unfold loss mass
  rw [sum_comm]
  simp only [e,← mul_sum,H.toTriple.total]
  decide

private lemma balance (i j : V) (x : G.low i = 1) (y : G.low j = 0) :
    G.seen j i = G.A i j * (G.w j-G.loss j) := by
  have r := H.cuts i x
  rw [H.full i x] at r
  rcases G.zero_one i j with u|u
  · have pt (k : V) : 2*G.low k ≤ (1-G.A i k)*G.seen k i := by
      rcases H.toTriple.bit k with a|a
      · rw [a,mul_zero]
        exact mul_nonneg (by have := G.zero_one i k; omega) (G.row_bound k i).1
      have b := (H.base i x).2.2 k
      rw [H.all_seen i k x a]
      omega
    have e := sat pt (by rw [r.2,← mul_sum,H.toTriple.total]; decide) j
    rw [u,y] at e
    simpa [u] using e.symm
  have pt (k : V) : G.loss k ≤ G.A i k*(G.w k-G.seen k i) := by
    by_cases z : G.loss k = 0
    · rw [z]; exact mul_nonneg (G.an _ _) (sub_nonneg.mpr (G.row_bound k i).2)
    have a := (H.triple k (by have := H.toTriple.loss_nonneg k; omega)).2.2.2 i x
    rw [a,one_mul]
    have p1 (t : V) (_ : t ∈ univ) :
        G.E k t*G.low t ≤ G.E k t-G.A i t*G.E k t := by
      linarith only [mul_le_mul_of_nonneg_left ((H.base i x).2.2 t) (G.E_nonneg k t)]
    have b := sum_le_sum p1
    rw [sum_sub_distrib] at b
    exact b
  have e := sat pt (by rw [r.1,H.total_loss]; decide) j
  rw [u,one_mul] at e ⊢
  omega

private lemma profile (i j : V) (x : G.low i = 1) :
    G.seen i j ^ 2 = G.seen i j + G.q j ^ 2 - 3*G.q j + 2 - 2*G.loss j ∧
    (G.q j = 3 → G.loss j = 0 → G.seen i j = 2) := by
  rcases H.toTriple.bit j with y|y
  · have u := G.cross i j x y
    rw [H.balance i j x y,H.isolated i x,H.toTriple.wt j,y] at u
    have := H.toTriple.count j
    have := G.row_bound i j
    have := (H.base i x).1
    have z := H.toTriple.loss_nonneg j
    rcases lt_or_eq_of_le z with l|l
    · obtain ⟨_,el,t,b⟩ := H.triple j l
      rw [b i x,t,el] at u
      rw [t,el]
      have := H.unit i j x
      have : G.seen i j = 0 ∨ G.seen i j = 1 := by omega
      rcases this with e|e <;> rw [e] <;> norm_num
    have e : G.E i j = 0 := by have := H.unit i j x; omega
    rw [← l,e] at u
    rw [← l]
    have a := H.toTriple.misses j i x
    rw [G.symm j i] at a
    have := G.zero_one i j
    have b : G.q j = 0 → G.A i j = 0 := by
      have p1 := single_le_sum (s := univ) (f := fun k => G.A j k * G.low k)
        (fun k _ => mul_nonneg (G.an _ _) (H.toTriple.nn k)) (mem_univ i)
      rw [x,mul_one,G.symm j i] at p1
      change _ ≤ G.q j at p1
      omega
    rcases G.zero_one i j with v|v <;> rw [v] at u
    · rw [show G.seen i j = 2-G.q j by omega]
      exact ⟨by ring,by omega⟩
    rw [show G.seen i j = G.q j-1 by omega]
    exact ⟨by ring,by omega⟩
  rw [H.all_seen j i y x,H.isolated j y,(H.base j y).2.1]
  norm_num

private lemma moments : (∑ j, G.q j) = 6*m+12 ∧ (∑ j, G.q j^2) = 12*m+24 := by
  have a := G.swap G.low (fun _ => 1)
  have f (i) : G.low i * G.act (fun _ => 1) i = (p-1)*G.low i := by
    have d : G.act (fun _ => 1) i = G.deg i := by simp [act,deg]
    rw [d,G.degree]
    rcases H.toTriple.bit i with x|x <;> rw [x] <;> ring
  simp only [f,← mul_sum,H.toTriple.total,one_mul] at a
  change _ = ∑ j, G.q j at a
  have b := G.swap G.low G.q
  have g (i) : G.low i * G.act G.q i = (4*m+8 : ℤ)*G.low i := by
    rcases H.toTriple.bit i with x|x
    · simp [x]
    have h := G.twice G.low 1 (fun j nz => (H.toTriple.bit j).resolve_left nz) i
    change G.act G.q i = _ - _ * G.q i + _ - G.loss i at h
    rw [H.toTriple.total,x,H.isolated i x,(H.base i x).2.1] at h
    rw [h,x]; ring
  simp only [g,← mul_sum,H.toTriple.total] at b
  change _ = ∑ j, G.q j * G.q j at b
  simp only [pow_two]
  constructor <;> omega

-- Counting walks of length two from the two ends of a deficit row
-- determines the deficit between those ends.
private lemma between (i : V) (x : G.low i = 1) :
    ∑ j, G.E i j * G.mass (G.E i) j = 6 := by
  have f (j : V) : G.E i j ≠ 0 → G.low j = 0 := fun nz => (H.top i j x nz).1
  have w : ∑ j, G.E i j = 2 := (H.base i x).1
  have a := G.swap (G.E i) (fun _ => 1)
  have d (j) : G.E i j * G.act (fun _ => 1) j = p*G.E i j := by
    by_cases z : G.E i j = 0
    · simp [z]
    have h : G.act (fun _ => 1) j = G.deg j := by simp [act,deg]
    rw [h,G.degree,f j z]; ring
  simp only [d,← mul_sum,w,one_mul] at a
  change _ = ∑ j, G.seen i j at a
  have c := sum_congr (s₁ := univ) rfl fun j _ => (H.profile i j x).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,H.moments.1,H.moments.2,
    H.total_loss,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at c
  have b := G.swap (G.E i) (G.act (G.E i))
  have g (j) : G.E i j * G.act (G.act (G.E i)) j =
      (3*m+9 : ℤ)*G.E i j - G.E i j * G.mass (G.E i) j := by
    by_cases z : G.E i j = 0
    · simp [z]
    have u := (H.top i j x z).2.2.2.1
    change G.act (G.E i) j = 0 at u
    rw [G.twice _ 0 f,w,f j z,u,((H.unit i j x).resolve_left z).1]; ring
  simp only [g,sum_sub_distrib,← mul_sum,w] at b
  simp only [pow_two,seen] at a c
  omega

private lemma cap (j : V) (l : 0 < G.loss j) :
    G.mass G.loss j ≤ 3 := by
  obtain ⟨c,u,v⟩ := H.clean
  have z (k) (a : 0 < G.loss k) : G.A c k = 1 := by
    obtain ⟨b,x,e⟩ := H.toTriple.supported k (by omega)
    have h := G.clean_neighbourhood c u v b
    rw [show G.x p b = -1 by unfold low at x; omega,(H.base b x).1,
      ((G.three_clean_internal H.size H.three c u v).1 b
        (by unfold low at x; omega)).1] at h
    have eq := sat (f := fun t => G.A c t * G.E b t) (g := G.E b)
      (fun t => mul_le_of_le_one_left (G.E_nonneg b t) (by have := G.zero_one c t; omega))
      (show G.w b ≤ ∑ t, G.A c t * G.E b t by rw [(H.base b x).1]; linarith only [h]) k
    rcases G.zero_one c k with a|a
    · rw [a,zero_mul] at eq; omega
    exact a
  obtain ⟨y,_,qj,_⟩ := H.triple j l
  have a := (G.clean_normal_capacity c u v j (by unfold low at y; omega)).1
  have b := H.toTriple.wt j
  have t (k : V) (_ : k ∈ univ) : G.E j k * G.loss k ≤ G.A c k * G.E j k := by
    by_cases d : G.loss k = 0
    · rw [d,mul_zero]; exact mul_nonneg (G.an _ _) (G.E_nonneg _ _)
    have p1 : 0 < G.loss k := by have := H.toTriple.loss_nonneg k; omega
    rw [z k p1,(H.triple k p1).2.1,mul_one,one_mul]
  exact (sum_le_sum t).trans (by omega)

private lemma impossible : False := by
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.low i ≠ 0 by
    rw [H.toTriple.total]; decide)
  have x := (H.toTriple.bit i).resolve_left nz
  have ub (j : V) : G.mass (G.E i) j ≤ G.mass G.loss j :=
    sum_le_sum (s := univ) fun k _ =>
      mul_le_mul_of_nonneg_left (H.toTriple.part i k x) (G.E_nonneg j k)
  have pt (j) : G.E i j * G.mass (G.E i) j ≤ 3 * G.E i j := by
    by_cases e : G.E i j = 0
    · simp [e]
    have h := H.cap j (by have := (H.top i j x e).2.1; omega)
    have := ub j
    rw [((H.unit i j x).resolve_left e).1]; omega
  obtain ⟨j,_,e⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, G.E i j) ≠ 0 by change G.w i ≠ 0; rw [(H.base i x).1]; decide)
  have v := sat pt (by rw [← mul_sum,H.between i x]
                       change 3 * G.w i ≤ 6
                       rw [(H.base i x).1]; decide) j
  rw [((H.unit i j x).resolve_left e).1] at v
  obtain ⟨y,l,qj,_,_⟩ := H.top i j x e
  have mx := H.cap j (by omega)
  have eq (k : V) (hk : G.E j k ≠ 0) : G.loss k = G.E i k := by
    have t := sat (f := fun r => G.E j r * G.E i r) (g := fun r => G.E j r * G.loss r)
      (fun r => mul_le_mul_of_nonneg_left (H.toTriple.part i r x) (G.E_nonneg j r))
      (show G.mass G.loss j ≤ G.mass (G.E i) j by omega) k
    exact (mul_left_cancel₀ hk t).symm
  have links (k : V) (hk : G.E j k ≠ 0) (yk : G.low k = 0) : G.q k = 3 := by
    by_contra z
    obtain ⟨b,_,nz⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ b, (1-G.A k b)*G.low b) ≠ 0 by
        simp only [sub_mul,one_mul,sum_sub_distrib,H.toTriple.total]
        change 3-G.q k ≠ 0; omega)
    have xb := (H.toTriple.bit b).resolve_left (by intro a; simp [a] at nz)
    have a : G.A b k = 0 := by
      rw [G.symm]; rcases G.zero_one k b with t|t <;> simp [t] at nz ⊢
    have t := H.balance b j xb y
    rw [(H.triple j (by omega)).2.2.2 b xb,one_mul] at t
    have h := sat (f := fun r => G.A b r * G.E j r + G.E j r * G.low r) (g := G.E j)
      (fun r => by linarith only [mul_le_mul_of_nonneg_left ((H.base b xb).2.2 r) (G.E_nonneg j r)])
      (by rw [sum_add_distrib]; change G.w j ≤ G.seen j b + G.loss j; omega) k
    rw [a,yk,zero_mul,mul_zero,add_zero] at h
    exact hk h.symm
  have bits (k : V) (_ : k ∈ univ) :
      G.A j k * G.E j k = G.E j k - G.E j k * G.E i k := by
    by_cases hk : G.E j k = 0
    · simp [hk]
    by_cases u : G.E i k = 0
    · have a : G.seen i k = 2 := by
        rcases H.toTriple.bit k with z|z
        · exact (H.profile i k x).2 (links k hk z) ((eq k hk).trans u)
        exact H.all_seen k i z x
      have t := sat (f := fun r => G.A k r*G.E i r) (g := G.E i)
        (fun r => mul_le_of_le_one_left (G.E_nonneg i r) (by have := G.zero_one k r; omega))
        (show G.w i ≤ G.seen i k by rw [(H.base i x).1,a]) j
      rw [G.symm k j,((H.unit i j x).resolve_left e).1,mul_one] at t
      rw [t,u]; ring
    have t := single_le_sum (s := univ) (f := fun r => G.A k r*G.E i r)
      (fun r _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ j)
    change _ ≤ G.seen i k at t
    rw [G.symm k j,((H.unit i j x).resolve_left e).1,mul_one,(H.top i k x u).2.2.2.1] at t
    rw [show G.A j k = 0 by have := G.an j k; omega,((H.unit i k x).resolve_left u).1]
    ring
  have a := sum_congr (s₁ := univ) rfl bits
  rw [sum_sub_distrib] at a
  change G.red j = G.w j - G.mass (G.E i) j at a
  have := G.color H.toTriple.odd j
  have := H.toTriple.wt j
  omega

end Independent

/-- With loss three the lower degree class cannot be independent. -/
theorem three_low_edge (size : m = 7 ∨ m = 9 ∨ m = 11) (t : G.T p = -3) :
    ∃ i j, G.x p i = -1 ∧ G.x p j = -1 ∧ G.A i j = 1 := by
  by_contra! no
  have iso (i : V) (x : G.low i = 1) : G.q i = 0 := by
    unfold q act
    refine sum_eq_zero fun j _ => ?_
    rcases G.three_two_degrees (by omega) t j with a|a
    · have h := no i j (by unfold low at x; omega) a
      rw [show G.A i j = 0 by have := G.zero_one i j; omega,zero_mul]
    simp [low,a]
  have lowTwo (i : V) (x : G.x p i = -1) : G.w i = 2 := by
    have e : G.low i = 1 := by simp [low,x]
    rw [G.row,t,e,iso i e]; decide
  obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3)
    (G.three_independent_clean size t lowTwo))
  exact Independent.impossible (G := G) ⟨⟨size,t,c,(mem_filter.mp hc).2⟩,iso⟩

namespace CleanSpectrum
noncomputable section
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma conjugate (s : ℝ) (S : ℤ) (hs : s^2 = S) (irr : Irrational s)
    (f : ℤ[X]) : (f.map (Int.castRingHom ℝ)).IsRoot s ↔
      (f.map (Int.castRingHom ℝ)).IsRoot (-s) := by
  have e : ∃ a b : ℤ, (f.map (Int.castRingHom ℝ)).eval s = a + b*s ∧
      (f.map (Int.castRingHom ℝ)).eval (-s) = a - b*s := by
    induction f using Polynomial.induction_on with
    | C a => exact ⟨a,0,by simp⟩
    | add f g hf hg =>
      obtain ⟨a,b,u,v⟩ := hf
      obtain ⟨c,d,w,z⟩ := hg
      refine ⟨a+c,b+d,?_⟩
      simp only [Polynomial.map_add,eval_add,u,v,w,z]
      push_cast; constructor <;> ring
    | monomial n c ih =>
      obtain ⟨a,b,u,v⟩ := ih
      refine ⟨b*S,a,?_⟩
      rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_mul,u,v,eval_X,eval_X]
      push_cast; rw [← hs]; constructor <;> ring
  obtain ⟨a,b,u,v⟩ := e
  rw [IsRoot.def,IsRoot.def,u,v]
  by_cases z : (b:ℝ) = 0
  · simp [z]
  have ne (k : ℤ) : s ≠ (k:ℝ)/b := by simpa using irr.ne_rat ((k:ℚ)/b)
  constructor
  · intro h
    apply (ne (-a) ((eq_div_iff z).2 (by push_cast; linarith))).elim
  intro h
  exact (ne a ((eq_div_iff z).2 (by linarith))).elim

private lemma multiplicity (s : ℝ) (S : ℤ) (hs : s^2 = S) (irr : Irrational s)
    (f : ℤ[X]) : rootMultiplicity s (f.map (Int.castRingHom ℝ)) =
      rootMultiplicity (-s) (f.map (Int.castRingHom ℝ)) := by
  by_cases z : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero z,Polynomial.map_C,rootMultiplicity_C,rootMultiplicity_C]
  have e := conjugate s S hs irr f
  by_cases r : (f.map (Int.castRingHom ℝ)).IsRoot s
  · have a := e.mp r
    have d := multiplicity s S hs irr f.derivative
    rw [← derivative_map,derivative_rootMultiplicity_of_root r,
      derivative_rootMultiplicity_of_root a] at d
    by_cases q : f.map (Int.castRingHom ℝ) = 0
    · simp [q]
    have := (rootMultiplicity_pos q).mpr r
    have := (rootMultiplicity_pos q).mpr a
    omega
  rw [rootMultiplicity_eq_zero r,rootMultiplicity_eq_zero (mt e.mpr r)]
termination_by f.natDegree
decreasing_by exact natDegree_derivative_lt z

private lemma paired (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (pos : 0 < S) (irr : Irrational (Real.sqrt S)) :
    let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
    Even Z.card ∧ ∑ i ∈ Z, h.eigenvalues i = 0 := by
  let s := Real.sqrt S
  let l := h.eigenvalues
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast pos.le)
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  let P := univ.filter fun i => s = l i
  let N := univ.filter fun i => -s = l i
  have eq : P.card = N.card := by
    have e := multiplicity s S ss irr A.charpoly
    rw [← Matrix.charpoly_map,← count_roots,← count_roots,h.roots_charpoly_eq_eigenvalues,
      Multiset.count_map,Multiset.count_map] at e
    simpa [P,N,l,Finset.card,Finset.filter] using e
  have dis : Disjoint P N := by
    refine disjoint_left.mpr fun i a b => ?_
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    linarith
  have split : (univ.filter fun i => l i ^ 2 = (S:ℝ)) = P ∪ N := by
    ext i
    simp only [P,N,mem_union,mem_filter,mem_univ,true_and,← ss]
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (a|a) <;> first | left; linarith | right; linarith
  change Even (univ.filter fun i => l i ^ 2 = (S:ℝ)).card ∧
    ∑ i ∈ univ.filter (fun i => l i ^ 2 = (S:ℝ)), l i = 0
  rw [split,card_union_of_disjoint dis,sum_union dis]
  have u : ∑ i ∈ P, l i = ∑ _ ∈ P, s := sum_congr rfl fun _ a => (mem_filter.mp a).2.symm
  have v : ∑ i ∈ N, l i = ∑ _ ∈ N, -s := sum_congr rfl fun _ a => (mem_filter.mp a).2.symm
  rw [u,v,sum_const,sum_const,eq]
  exact ⟨⟨_,rfl⟩,by simp⟩

private lemma diagonalize (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (D : Matrix ι ι ℝ) (u : ℝ) (nu : u ≠ 0)
    (sq : (A.map (Int.castRingHom ℝ)) * (A.map (Int.castRingHom ℝ)) =
      (S:ℝ) • (1 : Matrix ι ι ℝ) - u • D) :
    let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
    Z.card + D.rank = Fintype.card ι ∧
    ∑ i, h.eigenvalues i ^ 2 = ((A*A).trace : ℝ) := by
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  let B := A.map (Int.castRingHom ℝ)
  let l := h.eigenvalues
  let f := fun i => ((S:ℝ)-l i^2)/u
  have left : star U * U = 1 := Unitary.coe_star_mul_self _
  have right : U * star U = 1 := Unitary.coe_mul_star_self _
  have form : B = U * Matrix.diagonal l * star U := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using
      h.spectral_theorem
  have second : B*B = U * Matrix.diagonal (fun i => l i ^ 2) * star U := by
    rw [form,Matrix.mul_assoc,← Matrix.mul_assoc (star U),← Matrix.mul_assoc (star U),left,
      Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  have mid : star U * D * U = Matrix.diagonal f := by
    have e : star U * (B*B) * U = Matrix.diagonal (fun i => l i ^ 2) := by
      rw [second,← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul,
        Matrix.mul_assoc,left,Matrix.mul_one]
    change B * B = _ at sq
    rw [sq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,left,
      Matrix.mul_smul,Matrix.smul_mul] at e
    ext i j
    have eq := congrArg (fun M => M i j) e
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      Matrix.diagonal_apply,f] at eq ⊢
    split_ifs at eq ⊢
    · apply (eq_div_iff nu).mpr; linarith
    exact (mul_eq_zero.mp (show u * (star U * D * U) i j = 0 by linarith)).resolve_left nu
  have rank : D.rank = (Matrix.diagonal f).rank := by
    have rev : D = U * Matrix.diagonal f * star U := by
      rw [← mid,← Matrix.mul_assoc,← Matrix.mul_assoc,right,Matrix.one_mul,Matrix.mul_assoc,right,
        Matrix.mul_one]
    apply le_antisymm
    · exact (congrArg Matrix.rank rev).le.trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    exact (congrArg Matrix.rank mid).symm.le.trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  constructor
  · rw [rank,Matrix.rank_diagonal,Fintype.card_subtype]
    have test (i) : f i ≠ 0 ↔ ¬ h.eigenvalues i ^ 2 = (S:ℝ) := by
      rw [show f i = ((S:ℝ)-l i^2)/u from rfl, ne_eq, div_eq_zero_iff, or_iff_left nu,
        sub_eq_zero,eq_comm]
    simp only [test,card_filter_add_card_filter_not,card_univ]
  have tr := congrArg Matrix.trace second
  rw [Matrix.trace_mul_cycle U, left,Matrix.one_mul,Matrix.trace_diagonal] at tr
  rw [← tr]
  unfold B
  rw [← Matrix.map_mul]
  simp [Matrix.trace]

private lemma estimate (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (pos : 0 < S) (irr : Irrational (Real.sqrt S))
    (D : Matrix ι ι ℝ) (u : ℝ) (nu : u ≠ 0)
    (sq : (A.map (Int.castRingHom ℝ)) * (A.map (Int.castRingHom ℝ)) =
      (S:ℝ) • (1 : Matrix ι ι ℝ) - u • D) :
    let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
    Even Z.card ∧ Z.card + D.rank = Fintype.card ι ∧
    (∑ i ∈ Z, h.eigenvalues i) = 0 ∧
    A.trace^2 ≤ (D.rank:ℤ)*((A*A).trace - S*Z.card) := by
  let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
  obtain ⟨even,zero⟩ := paired A h S pos irr
  obtain ⟨rank,second⟩ := diagonalize A h S D u nu sq
  refine ⟨even,rank,zero,?_⟩
  have t : ∑ i, h.eigenvalues i = (A.trace : ℝ) := by
    simpa [Matrix.trace] using h.trace_eq_sum_eigenvalues.symm
  have tr : ∑ i ∈ Zᶜ, h.eigenvalues i = (A.trace : ℝ) := by
    rw [← sum_add_sum_compl Z] at t
    rw [zero,zero_add] at t
    exact t
  have zsq : (∑ i ∈ Z, h.eigenvalues i ^ 2) = ∑ _ ∈ Z, (S:ℝ) :=
    sum_congr rfl fun _ a => (mem_filter.mp a).2
  rw [← sum_add_sum_compl Z,zsq,sum_const,nsmul_eq_mul] at second
  have s : ∑ i ∈ Zᶜ, h.eigenvalues i ^ 2 = ((A*A).trace : ℝ) - (S:ℝ)*Z.card := by
    linarith only [second]
  have c : Zᶜ.card = D.rank := by rw [card_compl,← rank]; exact Nat.add_sub_cancel_left _ _
  have bound := sum_mul_sq_le_sq_mul_sq Zᶜ (fun _ => (1:ℝ)) h.eigenvalues
  simp only [one_mul,one_pow,tr,sum_const,nsmul_eq_mul,mul_one,c,s] at bound
  exact_mod_cast bound

-- Restrict the clean columns to the coordinates outside the clean set.
-- Their Gram matrix is S I minus the square of the clean principal block.
private lemma block (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (pos : 0 < S) (irr : Irrational (Real.sqrt S))
    (D : Matrix ι ι ℝ) (C : Finset ι)
    (comm : D * A.map (Int.castRingHom ℝ) = A.map (Int.castRingHom ℝ) * D)
    (zero : ∀ i, ∀ j ∈ C, D i j = 0)
    (sq : ∀ i ∈ C, ∀ j, (A*A) i j = if i = j then S else 0)
    (diag : ∀ i ∈ C, A i i = 4)
    (off : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → A i j ^ 2 = 1) :
    ∃ b : ℕ, Even b ∧ b ≤ C.card ∧ D.rank + 2*C.card ≤ Fintype.card ι + b ∧
      (4*(C.card:ℤ))^2 ≤ ((C.card:ℤ)-b)*(C.card*(C.card+15 : ℤ) - S*b) := by
  let B := A.map (Int.castRingHom ℝ)
  let L : Matrix C C ℤ := A.submatrix Subtype.val Subtype.val
  let R : Matrix ↥(Cᶜ) C ℝ := B.submatrix Subtype.val Subtype.val
  let F : Matrix ι ↥(Cᶜ) ℝ := D.submatrix id Subtype.val
  let J : Matrix ↥(Cᶜ) ι ℝ := Matrix.of fun i j => if i.val = j then 1 else 0
  have restrict (f : ι → ℝ) (hf : ∀ j ∈ C, f j = 0) : ∑ j : ↥(Cᶜ), f j = ∑ j, f j := by
    rw [← sum_subtype Cᶜ (fun _ => Iff.rfl) f,← sum_add_sum_compl C f,
      sum_eq_zero hf,zero_add]
  have fj : F * J = D := by
    ext i j
    simp only [F,J,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.of_apply,id_eq]
    rw [restrict (fun k => D i k * (if k = j then 1 else 0)) (fun k hk => by rw [zero i k hk,zero_mul])]
    simp
  have fr : F * R = 0 := by
    ext i j
    simp only [F,R,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,Matrix.zero_apply]
    rw [restrict (fun k => D i k * B k j) (fun k hk => by rw [zero i k hk,zero_mul])]
    change (D * B) i j = 0
    change D * B = B * D at comm
    rw [comm,Matrix.mul_apply]
    exact sum_eq_zero fun k _ => by rw [zero k _ j.property,mul_zero]
  have rank := Matrix.rank_add_rank_le_card_of_mul_eq_zero fr
  have small : D.rank ≤ F.rank := fj ▸ Matrix.rank_mul_le_left F J
  have sz : Fintype.card ↥(Cᶜ) + C.card = Fintype.card ι := by
    rw [Fintype.card_coe,card_compl,Nat.sub_add_cancel (card_le_univ C)]
  have l : (L.map (Int.castRingHom ℝ)).IsHermitian := h.submatrix Subtype.val
  have gram : L.map (Int.castRingHom ℝ) * L.map (Int.castRingHom ℝ) =
      (S:ℝ) • (1 : Matrix C C ℝ) - (1:ℝ) • (R.conjTranspose * R) := by
    ext i j
    have tot : (B*B) i j = if i = j then (S:ℝ) else 0 := by
      unfold B
      rw [← Matrix.map_mul,Matrix.map_apply,sq i i.property]
      simp
    rw [Matrix.mul_apply,← sum_add_sum_compl C,
      sum_subtype C (fun _ => Iff.rfl),sum_subtype Cᶜ (fun _ => Iff.rfl)] at tot
    have sy (k : ι) : B k i = B i k := by
      simpa only [Matrix.conjTranspose_apply,star_trivial] using congrArg (· i k) h.eq
    rw [one_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      mul_ite,mul_one,mul_zero,eq_sub_iff_add_eq]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,R,
      Matrix.submatrix_apply,sy]
    exact tot
  obtain ⟨ev,rk,_,cs⟩ := estimate L l S pos irr _ 1 one_ne_zero gram
  rw [Fintype.card_coe] at rk
  have smaller := Matrix.rank_mul_le_right R.conjTranspose R
  have tr : L.trace = 4*(C.card : ℤ) := by
    have v (i : C) : L i i = 4 := diag i i.property
    simp [Matrix.trace,v,mul_comm]
  have sym (i j : C) : L j i = L i j := by
    have v := congrArg (· i j) l.eq
    simpa [Matrix.conjTranspose_apply] using v
  have row (i j : C) : L i j * L j i = 1 + if i = j then 15 else 0 := by
    rw [sym i j,← pow_two]
    by_cases v : i = j
    · subst j; rw [show L i i = 4 from diag i i.property]; norm_num
    rw [if_neg v,add_zero]
    exact off i i.property j j.property (fun e => v (Subtype.ext e))
  have second : (L*L).trace = (C.card:ℤ)*(C.card+15) := by
    simp [Matrix.trace,Matrix.mul_apply,row,sum_add_distrib]
  rw [tr,second] at cs
  refine ⟨_,ev,by omega,by omega,?_⟩
  rw [show (C.card:ℤ)-(↑(#{i | l.eigenvalues i ^ 2 = (S:ℝ)}) : ℤ) =
    ((R.conjTranspose * R).rank:ℤ) by omega]
  exact cs

end
end CleanSpectrum

private lemma entries (i j : V) :
    G.borderedAdjacency (some i) (some j) =
      2*G.A i j-1 + (if i = j then 5+2*G.x p i else 0) ∧
    G.borderedDeficit (some i) (some j) =
      G.E i j - (if i = j then G.x p i^2+4*G.x p i else 0) := ⟨rfl,rfl⟩

private lemma border_diag (i : V) :
    G.borderedAdjacency (some i) (some i) = 4+2*G.x p i ∧
    G.borderedDeficit (some i) (some i) = -(G.x p i^2+4*G.x p i) := by
  rw [(G.entries i i).1,(G.entries i i).2,G.loopless,show G.E i i = 0 by simp [E]]
  simp; ring

private lemma border_symm (i j : Option V) :
    G.borderedAdjacency i j = G.borderedAdjacency j i ∧
    G.borderedDeficit i j = G.borderedDeficit j i := by
  cases i <;> cases j <;> try exact ⟨rfl,rfl⟩
  rename_i i j
  rw [(G.entries i j).1,(G.entries j i).1,(G.entries i j).2,(G.entries j i).2,
    G.symm,G.E_symm]
  by_cases e : i = j
  · subst j; exact ⟨rfl,rfl⟩
  simp [e,Ne.symm e]

private lemma border_traces :
    G.borderedAdjacency.trace = 4*vN-2+2*G.T p ∧
    (G.borderedAdjacency * G.borderedAdjacency).trace =
      (vN+1)*(vN+16)-4*(3-G.Q p-4*G.T p) := by
  have b : G.borderedAdjacency none none = -2 := rfl
  have d : G.borderedDeficit none none = 3 := rfl
  simp only [Matrix.trace,Matrix.diag_apply,G.gap6_bordered_equations.1,if_true,
    Fintype.sum_option,b,d,fun i => (G.border_diag i).1,fun i => (G.border_diag i).2,
    sum_sub_distrib,sum_add_distrib,← mul_sum,sum_neg_distrib,sum_const,card_univ,
    Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,T,Q]
  push_cast; constructor <;> ring

private lemma irrational_size (size : m = 7 ∨ m = 9 ∨ m = 11) :
    Irrational (Real.sqrt (↑(vN+16) : ℝ)) := by
  rw [irrational_sqrt_intCast_iff_of_nonneg (by omega)]
  rintro ⟨a,ha⟩
  rcases size with h|h|h <;> rw [h] at ha <;> norm_num at ha
  · rcases le_or_gt a (-8) with l|l <;> rcases le_or_gt a 7 with b|b <;> nlinarith
  all_goals rcases le_or_gt a (-9) with l|l <;> rcases le_or_gt a 8 with b|b <;> nlinarith

/-- The eigenvalues over the zero eigenspace of the bordered deficit
occur in opposite pairs. The remaining eigenvalues carry the full trace.
For any clean set the last inequality controls the loss of dimension
when its coordinate vectors and their images span overlapping spaces. -/
theorem gap6_kernel_trace (size : m = 7 ∨ m = 9 ∨ m = 11) :
    let B := G.borderedAdjacency.map (Int.castRingHom ℝ)
    let K := G.borderedDeficit.map (Int.castRingHom ℝ)
    let r := (K.rank : ℤ)
    ∃ h : B.IsHermitian,
      let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (↑(vN+16) : ℝ)
      Even Z.card ∧ Z.card + K.rank = 4*m+14 ∧
      (∑ i ∈ Z, h.eigenvalues i) = 0 ∧
      (4*vN-2+2*G.T p)^2 ≤ r*((vN+16)*r - 4*(3-G.Q p-4*G.T p)) ∧
      ∀ C : Finset V, (∀ i ∈ C, G.x p i = 0 ∧ G.w i = 0) →
        ∃ b : ℕ, Even b ∧ b ≤ C.card ∧ K.rank + 2*C.card ≤ 4*m+14+b ∧
          (4*(C.card:ℤ))^2 ≤ ((C.card:ℤ)-b)*(C.card*(C.card+15 : ℤ) - (vN+16)*b) := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  let B := A.map (Int.castRingHom ℝ)
  let K := D.map (Int.castRingHom ℝ)
  have herm : B.IsHermitian := by
    ext i j
    simp [B,A,Matrix.conjTranspose_apply,(G.border_symm j i).1]
  have sq : B * B = (↑(vN+16) : ℝ) • (1 : Matrix (Option V) (Option V) ℝ) - (4:ℝ) • K := by
    unfold B
    rw [← Matrix.map_mul]
    ext i j
    simp only [A,Matrix.map_apply,G.gap6_bordered_equations.1,Int.coe_castRingHom,
      Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,K,D]
    split <;> push_cast <;> ring
  have pos : 0 < vN+16 := by omega
  have irr := irrational_size size
  have order : Fintype.card (Option V) = 4*m+14 := by simp
  obtain ⟨ev,rk,zero,cs⟩ := CleanSpectrum.estimate A herm _ pos irr K 4 (by norm_num) sq
  rw [order] at rk
  refine ⟨herm,ev,rk,zero,?_,?_⟩
  · unfold A at cs
    rw [G.border_traces.1,G.border_traces.2] at cs
    have e : vN+1 = ((#{i | herm.eigenvalues i ^ 2 = (↑(vN+16) : ℝ)}) : ℤ) + K.rank := by omega
    rw [e] at cs
    exact cs.trans (le_of_eq (by ring))
  intro C hc
  let F := C.image some
  have card : F.card = C.card := card_image_of_injective C (Option.some_injective _)
  have z (i) (hi : i ∈ F) (j) : D i j = 0 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨x,w⟩ := hc a ha
    cases j with
    | none => change -G.x p a = 0; omega
    | some j =>
      have t := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E a)
        (fun k _ => G.E_nonneg a k)).mp w j (mem_univ j)
      simp [D,(G.entries a j).2,t,x]
  have zk (i j) (hj : j ∈ F) : K i j = 0 := by
    have t : D i j = D j i := (G.border_symm i j).2
    simp [K,t,z j hj]
  have comm : K * B = B * K := by
    unfold B A K D
    rw [← Matrix.map_mul,← Matrix.map_mul,G.gap6_bordered_equations.2]
  have ss (i) (hi : i ∈ F) (j) : (A*A) i j = if i = j then vN+16 else 0 := by
    rw [show (A*A) i j = _ - 4*D i j from G.gap6_bordered_equations.1 i j,z i hi j]
    ring
  have diag (i) (hi : i ∈ F) : A i i = 4 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    simp [A,(G.border_diag a).1,(hc a ha).1]
  have off (i) (hi : i ∈ F) (j) (hj : j ∈ F) (ne : i ≠ j) : A i j ^ 2 = 1 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    have ab : a ≠ b := by simpa using ne
    rcases G.zero_one a b with h|h <;> norm_num [A,(G.entries a b).1,ab,h]
  have b := CleanSpectrum.block A herm _ pos irr K F comm zk ss diag off
  rw [card,order] at b
  exact b

private def cleans := univ.filter fun i => G.x p i = 0 ∧ G.w i = 0

private lemma clean_exists (size : m = 7 ∨ m = 9) :
    ∃ c, G.x p c = 0 ∧ G.w c = 0 := by
  rcases size with h|h
  · exact G.forty_one_clean h
  exact G.forty_nine_clean h

private lemma total_mass : G.W = 3*(vN-G.Q p) := by
  rw [G.compass_global p,(G.constants).2.2.2.1,(G.constants).2.2.2.2]
  push_cast; ring

private lemma range_low (size : m = 7 ∨ m = 9) (i : V) :
    G.low i = 0 ∨ G.low i = 1 ∨ G.low i = 2 := by
  have := (G.odd_gap_six_reduction (by omega)).1 i
  unfold low; omega

private lemma offset_sums (size : m = 7 ∨ m = 9) :
    3 ≤ -G.T p ∧ -G.T p ≤ G.Q p ∧ G.Q p ≤ -2*G.T p ∧ G.Q p ≤ vN ∧ G.T p % 2 = 1 := by
  have b (i : V) (_ : i ∈ univ) : -G.x p i ≤ G.x p i ^ 2 ∧ G.x p i ^ 2 ≤ -2*G.x p i := by
    have := G.range_low size i
    unfold low at this
    rcases this with u|u|u <;> constructor <;> nlinarith
  have l := sum_le_sum (s := univ) fun i hi => (b i hi).1
  have r := sum_le_sum (s := univ) fun i hi => (b i hi).2
  rw [sum_neg_distrib] at l
  rw [← mul_sum] at r
  have w : 0 ≤ G.W := sum_nonneg (s := univ) fun i _ => G.w_nonneg i
  rw [G.total_mass] at w
  have t := (G.gap6_odd_reduction (by omega)).2.2
  exact ⟨by omega,l,r,by omega,t.1⟩

private lemma row_min (size : m = 7 ∨ m = 9) (c : V) (x : G.x p c = 0) (z : G.w c = 0)
    (i : V) : 2 + 2*(G.A c i * G.low i) - (if i ∈ G.cleans then 2 else 0) ≤ G.w i := by
  have odd : Odd m := by rcases size with h|h <;> rw [h] <;> decide
  have ev := (G.gap6_odd_deficit_parity odd i).1
  have nn := G.w_nonneg i
  have h := G.clean_neighbourhood c x z i
  have seen : 0 ≤ ∑ j, G.A c j * G.E i j := (G.row_bound i c).1
  have red := G.zero_one c i
  have main := G.gap6_odd_reduction (by omega)
  simp only [cleans,mem_filter,mem_univ,true_and,low]
  have d := G.range_low size i
  unfold low at d
  rcases d with a|a|a
  · rw [show G.x p i = 0 by omega,neg_zero,mul_zero]
    split <;> omega
  · have xi : G.x p i = -1 := by omega
    have := main.2.2.2.2.1 i xi
    rw [xi] at h ⊢
    split <;> omega
  have xi : G.x p i = -2 := by omega
  have nz : G.w i ≠ 0 := by
    intro w
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E i)
      (fun j _ => G.E_nonneg i j)).mp w
    have t := main.2.2.2.2.2 i xi
    have b : ∑ j, G.E i j^2 = 0 := sum_eq_zero fun j hj => by rw [e j hj]; decide
    have := G.offset_sums size
    omega
  rw [xi] at h ⊢
  split <;> omega

private lemma mass_floor (size : m = 7 ∨ m = 9) :
    3 * G.Q p - G.T p ≤ vN + 3 + 2*(G.cleans.card:ℤ) := by
  obtain ⟨c,x,z⟩ := G.clean_exists size
  have t := sum_le_sum (s := univ) fun i _ => G.row_min size c x z i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  change ↑(4*m+13)*2 + 2*G.q c - _ ≤ G.W at t
  have r := G.row c
  rw [show G.low c = 0 by simp [low,x]] at r
  rw [G.total_mass] at t
  omega

private lemma tangent (r s t v a : ℤ) (hr : 0 < r)
    (h : t^2 ≤ r*(s*r-4*v)) : 2*a*t + 4*v ≤ (s+a^2)*r := by
  by_contra! e
  nlinarith only [h,sq_nonneg (t-a*r),mul_lt_mul_of_pos_left e hr]

private lemma rank_limits (size : m = 7 ∨ m = 9) :
    let r := ((G.borderedDeficit.map (Int.castRingHom ℝ)).rank : ℤ)
    14*(4*vN-2+2*G.T p) + 4*(3-G.Q p-4*G.T p) ≤ (vN+65)*r ∧
    16*(4*vN-2+2*G.T p) + 4*(3-G.Q p-4*G.T p) ≤ (vN+80)*r ∧
    ∀ a : ℕ, a ≤ G.cleans.card →
      ∃ b : ℕ, Even b ∧ b ≤ a ∧ r+2*a ≤ vN+1+b ∧
        (4*(a:ℤ))^2 ≤ ((a:ℤ)-b)*(a*(a+15:ℤ) - (vN+16)*b) := by
  let r := ((G.borderedDeficit.map (Int.castRingHom ℝ)).rank : ℤ)
  obtain ⟨_,_,_,_,cs,block⟩ := G.gap6_kernel_trace (by omega)
  have hr : 0 < r := by
    have := G.offset_sums size
    by_contra! h
    have u : 0 ≤ r := by unfold r; positivity
    have z : r = 0 := by omega
    change _ ≤ r*_ at cs
    rw [z,zero_mul] at cs
    nlinarith [show 0 < 4*vN-2+2*G.T p by omega]
  refine ⟨?_,?_,?_⟩
  · convert tangent _ _ _ _ 7 hr cs using 1 <;> ring
  · convert tangent _ _ _ _ 8 hr cs using 1 <;> ring
  intro a ha
  obtain ⟨C,sub,card⟩ := exists_subset_card_eq ha
  obtain ⟨b,e,s,u,v⟩ := block C fun i hi => (mem_filter.mp (sub hi)).2
  rw [card] at s u v
  exact ⟨b,e,s,by omega,v⟩

set_option maxHeartbeats 2500000 in
private lemma numerical (n t q r : ℤ) (c : ℕ)
    (size : n = 41 ∨ n = 49) (range : 3 ≤ t ∧ t ≤ q ∧ q ≤ 2*t ∧ q ≤ n ∧ (-t)%2 = 1)
    (floor : 3*q+t ≤ n+3+2*c)
    (lo : 14*(4*n-2-2*t)+4*(3-q+4*t) ≤ (n+65)*r)
    (hi : 16*(4*n-2-2*t)+4*(3-q+4*t) ≤ (n+80)*r)
    (block : ∀ a : ℕ, a ≤ c → ∃ b : ℕ, Even b ∧ b ≤ a ∧ r+2*a ≤ n+1+b ∧
        (4*(a:ℤ))^2 ≤ ((a:ℤ)-b)*(a*(a+15:ℤ)-(n+16)*b)) :
    (n = 41 ∧ c ≤ 11 ∧ t ≤ 15 ∧ (t ≤ 7 → c ≤ 10)) ∨
    (n = 49 ∧ c ≤ 15 ∧ t ≤ 19 ∧ (t ≤ 11 → c ≤ 14)) := by
  rcases size with h|h <;> subst n <;> norm_num at lo hi
  · have first : c < 15 := by
      by_contra! u
      obtain ⟨b,ev,l,e,v⟩ := block 15 u
      norm_num at e v
      rw [Nat.even_iff] at ev
      have bmin : 4 ≤ b := by omega
      nlinarith
    have second : c < 12 := by
      by_contra! u
      obtain ⟨b,ev,l,e,v⟩ := block 12 u
      norm_num at e v
      rw [Nat.even_iff] at ev
      have bmin : 2 ≤ b := by omega
      nlinarith
    refine .inl ⟨rfl,by omega,by omega,fun t7 => ?_⟩
    by_contra! u
    obtain ⟨b,ev,l,e,v⟩ := block 11 u
    norm_num at e v
    rw [Nat.even_iff] at ev
    have bmin : 2 ≤ b := by omega
    nlinarith
  have first : c < 18 := by
    by_contra! u
    obtain ⟨b,ev,l,e,v⟩ := block 18 u
    norm_num at e v
    rw [Nat.even_iff] at ev
    have bmin : 4 ≤ b := by omega
    nlinarith
  have second : c < 16 := by
    by_contra! u
    obtain ⟨b,ev,l,e,v⟩ := block 16 u
    norm_num at e v
    rw [Nat.even_iff] at ev
    have bmin : 4 ≤ b := by omega
    nlinarith
  refine .inr ⟨rfl,by omega,by omega,fun t11 => ?_⟩
  by_contra! u
  obtain ⟨b,ev,l,e,v⟩ := block 15 u
  norm_num at e v
  rw [Nat.even_iff] at ev
  have bmin : 4 ≤ b := by omega
  nlinarith

/-- Upper bounds for the clean set and the odd total degree loss. -/
theorem clean_loss_bounds (size : m = 7 ∨ m = 9) :
    let c := #{i | G.x p i = 0 ∧ G.w i = 0}
    let t := -G.T p
    3 ≤ t ∧ t % 2 = 1 ∧ 3*G.Q p + t ≤ vN+3+2*c ∧
      ((m = 7 ∧ c ≤ 11 ∧ t ≤ 15 ∧ (t ≤ 7 → c ≤ 10)) ∨
       (m = 9 ∧ c ≤ 15 ∧ t ≤ 19 ∧ (t ≤ 11 → c ≤ 14))) := by
  obtain ⟨lo,hi,block⟩ := G.rank_limits size
  have f := G.mass_floor size
  have s := G.offset_sums size
  have b := numerical vN (-G.T p) (G.Q p) _ G.cleans.card
    (by omega) (by omega) (by omega) (by linarith only [lo]) (by linarith only [hi]) block
  unfold cleans at *
  refine ⟨s.1,by omega,by omega,?_⟩
  rcases b with u|u
  · exact .inl ⟨by omega,u.2⟩
  exact .inr ⟨by omega,u.2⟩

private lemma missed_weight (size : m = 7 ∨ m = 9) (i j : V) :
    G.q i + (1-G.A i j)*G.low j ≤ -G.T p := by
  have a := single_le_sum (s := univ) (f := fun k => G.low k - G.A i k*G.low k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (by have := G.range_low size k; omega)
      (by have := G.zero_one i k; omega))) (mem_univ j)
  rw [sum_sub_distrib,G.low_sum] at a
  change _ ≤ _ - G.q i at a
  linarith only [a]

private lemma endpoint (i j : V) : G.seen j i + G.E i j ≤ G.w j := by
  have a := single_le_sum (s := univ) (f := fun k => G.E j k-G.A i k*G.E j k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg j k)
      (by have := G.zero_one i k; omega))) (mem_univ i)
  rw [G.loopless,zero_mul,sub_zero,G.E_symm j i,sum_sub_distrib] at a
  change G.E i j ≤ G.w j - G.seen j i at a
  omega

private lemma cut_flip (i : V) :
    (∑ j, G.A i j*(G.w j - ∑ k, G.A i k*G.E k j)) =
      ∑ j, (1-G.A i j)*G.seen j i := by
  have sum : ∑ j, G.seen j i = ∑ j, G.A i j * G.w j := by
    unfold seen act w
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [G.E_symm]
  have b (j : V) : (∑ k, G.A i k * G.E k j) = G.seen j i :=
    sum_congr rfl fun k _ => by rw [G.E_symm k j]
  simp only [b,mul_sub,sub_mul,one_mul,sum_sub_distrib,sum]

private lemma mixed_second (f : V → ℤ) (i : V) :
    G.act (G.act f) i = (m+4-G.low i)*(∑ j, f j) - (∑ j, G.low j*f j)
      - (5-G.low i)*G.act f i + (∑ j, G.A i j*(G.low j*f j)) +
      (m+1+G.low i)*f i - G.mass f i := by
  have t (j) : G.A2 i j*f j =
      (m+4-G.low i)*f j - G.low j*f j - (5-G.low i)*(G.A i j*f j) +
      G.A i j*(G.low j*f j) + (if i = j then (m+1+G.low i)*f j else 0) - G.E i j*f j := by
    rw [G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1]
    unfold low
    split_ifs <;> ring
  have e : G.act (G.act f) i = ∑ j, G.A2 i j * f j := by
    simp only [act,A2,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,
    act,mass]

private structure Five (G : BookGraph (4*m+13) m (m+6)) (i : V) : Prop where
  size : m = 7 ∨ m = 9
  five : G.T p = -5
  offset : G.low i = 2

namespace Five
variable {G : BookGraph (4*m+13) m (m+6)} {i : Fin (4*m+13)} (H : Five G i)
include H

private lemma bounds :
    7 ≤ G.Q p ∧ (m = 7 ∧ G.cleans.card ≤ 10 ∨ m = 9 ∧ G.cleans.card ≤ 14) ∧
    0 < G.loss i := by
  have a := G.clean_loss_bounds H.size
  have t := H.five
  change 3 ≤ -G.T p ∧ _ ∧ _ ∧ _ at a
  unfold cleans
  have b (k) : 0 ≤ G.x p k^2 + G.x p k := by
    have := G.range_low H.size k
    unfold low at this
    rcases this with z|z|z <;> nlinarith
  have q := single_le_sum (s := univ) (f := fun k => G.x p k^2 + G.x p k)
    (fun k _ => b k) (mem_univ i)
  rw [sum_add_distrib] at q
  change _ ≤ G.Q p+G.T p at q
  have xi : G.x p i = -2 := by have := H.offset; unfold low at this; omega
  rw [xi] at q
  have nonneg : 0 ≤ G.U p i + G.S p i := by
    unfold U S
    rw [← sum_add_distrib]
    refine sum_nonneg fun k _ => ?_
    rw [← mul_add]; exact mul_nonneg (G.an _ _) (b k)
  have size := H.size
  have e := G.second_offset_clean_count (by omega)
    (fun k => ((G.odd_gap_six_reduction (by omega)).1 k).1) i xi
  rw [G.loss_eq]
  omega

private lemma wt (j : V) : (G.low j = 0 → G.w j = 2*G.q j-2) ∧
    (G.low j ≠ 0 → G.w j = 2*G.q j) ∧ G.q j + G.low j ≤ 5 := by
  have b := G.missed_weight H.size j j
  rw [G.loopless,H.five] at b
  rw [G.row,H.five]
  rcases G.range_low H.size j with h|h|h <;> rw [h] at b ⊢ <;> omega

private lemma qi : G.w i = 2*G.q i ∧ G.q i ≤ 3 := by
  have := H.wt i; have := H.offset; omega

private lemma misses (j : V) : G.q j ≤ 3+2*G.A i j := by
  have a := G.missed_weight H.size j i
  rw [H.offset,G.symm j i,H.five] at a
  omega

private lemma comm (j : V) (ne : i ≠ j) :
    G.seen j i = G.seen i j + G.q j - G.q i +
      (G.low j-2)*(1-G.low j-(2-G.low j)*G.A i j-G.E i j) := by
  have a := G.commutator_eq p i j
  rw [sum_sub_distrib,G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1,
    if_neg ne] at a
  simp_rw [fun k => G.E_symm k j,fun k => G.symm k j,fun k => mul_comm (G.E i k) (G.A j k)] at a
  have xi : G.x p i = -2 := by have := H.offset; unfold low at this; omega
  rw [xi] at a
  rw [G.count_eq,G.count_eq,G.symm i j,G.E_symm i j]
  unfold seen act low
  linarith only [a]

private lemma normal (j : V) (y : G.low j = 0) :
    G.E i j ≤ 1 ∧
    G.seen i j + 3*G.E i j ≤ G.q i + G.q j - 4*G.A i j ∧
    G.seen j i = G.seen i j + G.q j - G.q i + 4*G.A i j + 2*G.E i j - 2 := by
  have ne : i ≠ j := by have := H.offset; rintro rfl; omega
  have a := H.comm j ne
  rw [y] at a
  have := (H.wt j).1 y
  have := G.endpoint i j
  have := H.misses j
  have := H.qi
  have := (G.row_bound i j).1
  have := G.zero_one i j
  have := (H.wt j).2.2
  refine ⟨?_,by omega,by omega⟩
  by_contra! h
  have miss : G.q j = 3 ∧ G.A j i = 0 := by rw [G.symm j i]; omega
  have pt (k : V) : G.A j k*G.low k + (if i = k then 2 else 0) ≤ G.low k := by
    by_cases v : i = k
    · subst k; rw [miss.2,H.offset]; simp
    rw [if_neg v,add_zero]
    exact mul_le_of_le_one_left (by have := G.range_low H.size k; omega)
      (by have := G.zero_one j k; omega)
  have eq := sat pt (by
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ i),G.low_sum,H.five]
    change -(-5:ℤ) ≤ G.q j + 2; omega)
  have f (k : V) (_ : k ∈ univ) :
      G.E i k*G.low k ≤ 2*(G.A j k*G.E i k) := by
    by_cases n : i = k
    · subst k; simp [E]
    have z := eq k
    rw [if_neg n,add_zero] at z
    have d := G.range_low H.size k
    rcases G.zero_one j k with u|u <;> rw [u] at z ⊢
    · rw [show G.low k = 0 by omega]; simp
    rw [one_mul,mul_comm (G.E i k)]
    exact mul_le_mul_of_nonneg_right (by omega) (G.E_nonneg _ _)
  have t := sum_le_sum f
  rw [← mul_sum] at t
  change G.loss i ≤ 2*G.seen i j at t
  have := H.bounds.2.2
  omega

private lemma two (j : V) (y : G.low j = 2) : G.E i j ≤ 2 := by
  obtain ⟨c,x,z⟩ := G.clean_exists H.size
  have r := G.row c
  rw [H.five,show G.low c = 0 by simp [low,x]] at r
  have t (k) (u : G.low k = 2) : G.A c k = 0 := by
    have b := single_le_sum (s := univ) (f := fun a => G.A c a*G.low a)
      (fun a _ => mul_nonneg (G.an _ _) (by have := G.range_low H.size a; omega)) (mem_univ k)
    change _ ≤ G.q c at b
    rw [u] at b
    have := G.an c k
    omega
  have a := G.clean_neighbourhood c x z i
  rw [t i H.offset,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at a
  have b := single_le_sum (s := univ) (f := fun k => G.E i k - G.A c k*G.E i k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg i k)
      (by have := G.zero_one c k; omega))) (mem_univ j)
  rw [sum_sub_distrib,t j y,zero_mul,sub_zero] at b
  change G.E i j ≤ G.w i - _ at b
  have := H.qi; omega

private lemma large (j : V) (e : 3 ≤ G.E i j) :
    G.low j = 1 ∧ G.A i j = 1 ∧ G.q j = 4 ∧ G.q i = 3 ∧ G.E i j = 3 ∧ G.seen i j = 0 := by
  have y : G.low j = 1 := by
    rcases G.range_low H.size j with z|z|z
    · have := (H.normal j z).1; omega
    · exact z
    have := H.two j z; omega
  have ne : i ≠ j := by have := H.offset; rintro rfl; omega
  have pair : G.q j ≤ 2+2*G.A i j := by
    have f (k : V) (_ : k ∈ univ) :
        G.A j k*G.low k + (if i = k then 2-2*G.A i j else 0) +
          (if j = k then 1 else 0) ≤ G.low k := by
      by_cases a : i = k
      · subst k; rw [if_pos rfl,if_neg ne.symm,H.offset,G.symm j i]; omega
      by_cases b : j = k
      · subst k; simp [a,y,G.loopless]
      rw [if_neg a,if_neg b,add_zero,add_zero]
      exact mul_le_of_le_one_left (by have := G.range_low H.size k; omega)
        (by have := G.zero_one j k; omega)
    have h := sum_le_sum f
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,G.low_sum,H.five] at h
    change G.q j + _ + _ ≤ _ at h
    omega
  have a := H.comm j ne
  rw [y] at a
  have := H.wt j
  have := G.endpoint i j
  have := H.misses j
  have := H.qi
  have := (G.row_bound i j).1
  have := G.zero_one i j
  omega

private lemma close (j : V) (x : G.low j = 1) (qj : G.q j = 4) (k : V)
    (ne : j ≠ k) (y : G.low k ≠ 0) : G.A j k = 1 := by
  have t (r : V) : G.A j r*G.low r + (if j = r then 1 else 0) ≤ G.low r := by
    by_cases h : j = r
    · subst r; simp [x,G.loopless]
    rw [if_neg h,add_zero]
    exact mul_le_of_le_one_left (by have := G.range_low H.size r; omega)
      (by have := G.zero_one j r; omega)
  have a := sat t (by
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ j),G.low_sum,H.five]
    change -(-5:ℤ) ≤ G.q j+1; omega) k
  rw [if_neg ne,add_zero] at a
  exact (G.zero_one j k).resolve_left (by intro h; rw [h,zero_mul] at a; exact y a.symm)

private lemma spill (j k : V) :
    G.A j k * G.seen i k ≤ 3*G.A j k + G.A j k*G.A k i +
      2*(G.A j k*G.low k) + (if k ∈ G.cleans then 1 else 0) +
      (1-G.A i k)*G.seen k i - (if i = k then G.red i else 0) := by
  have b := G.row_bound i k
  have := H.qi
  by_cases ne : i = k
  · subst k
    unfold red
    rw [G.loopless,if_pos rfl,H.offset]
    rcases G.zero_one j i with u|u <;> rw [u] <;> split <;> omega
  rw [if_neg ne,sub_zero,G.symm k i]
  have z := (G.row_bound k i).1
  have p1 := G.E_nonneg i k
  rcases G.zero_one j k with u|u
  · rw [u]
    rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega
  rw [u]
  have w := H.wt k
  have := G.w_nonneg k
  rcases G.range_low H.size k with x|x|x
  · have t := H.normal k x
    have d : k ∈ G.cleans ↔ G.w k = 0 := by
      have y : G.x p k = 0 := by unfold low at x; omega
      simp [cleans,y]
    simp only [d]
    rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega
  · have t := H.comm k ne
    rw [x] at t
    rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega
  rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega

-- A triple entry would force too many two-step walks from its endpoint.
private lemma cap (j : V) : G.E i j ≤ 2 := by
  by_contra! h
  obtain ⟨x,a,qj,qi,e,t⟩ := H.large j h
  have wi : G.w i = 6 := by have := H.qi; omega
  have wj : G.w j = 8 := by have := H.wt j; omega
  have other (k : V) (ne : j ≠ k) : G.E i k ≤ 1 ∧ G.low k * G.E i k = 0 := by
    by_cases y : G.low k = 0
    · exact ⟨(H.normal k y).1,by rw [y,zero_mul]⟩
    have u := single_le_sum (s := univ) (f := fun r => G.A j r * G.E i r)
      (fun r _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ k)
    change _ ≤ G.seen i j at u
    rw [H.close j x qj k ne y,one_mul,t] at u
    have := G.E_nonneg i k
    rw [show G.E i k = 0 by omega,mul_zero]
    omega
  have sq : ∑ k, G.E i k^2 = 12 := by
    have b (k) (_ : k ∈ univ) :
        G.E i k ^ 2 = G.E i k + (if j = k then 6 else 0) := by
      by_cases ne : j = k
      · subst k; rw [e,if_pos rfl]; decide
      have := (other k ne).1
      have := G.E_nonneg i k
      rw [if_neg ne]
      rcases show G.E i k = 0 ∨ G.E i k = 1 by omega with u|u <;> rw [u] <;> decide
    rw [sum_congr rfl b,sum_add_distrib,sum_ite_eq,if_pos (mem_univ j)]
    change G.w i + 6 = 12; omega
  have sl : ∑ k, G.low k*G.E i k = 3 := by
    have r (k) (_ : k ∈ univ) : G.low k*G.E i k = if j = k then 3 else 0 := by
      by_cases u : j = k
      · subst k; simp [x,e]
      rw [if_neg u,(other k u).2]
    rw [sum_congr rfl r]; simp
  have dd : G.mass (G.E i) j ≤ 5 := by
    have b (k : V) (_ : k ∈ univ) :
        G.E j k * G.E i k ≤ G.E j k - (if i = k then 3 else 0) := by
      by_cases u : i = k
      · subst k; simp [G.E_symm j i,e,show G.E i i = 0 by simp [E]]
      rw [if_neg u,sub_zero]
      by_cases v : j = k
      · subst k; simp [E]
      exact mul_le_of_le_one_right (G.E_nonneg _ _) (other k v).1
    have r := sum_le_sum b
    rw [sum_sub_distrib,sum_ite_eq,if_pos (mem_univ i)] at r
    change G.mass (G.E i) j ≤ G.w j-3 at r
    omega
  have lo : 9*m+16 ≤ G.act (G.seen i) j := by
    have p1 : 0 ≤ ∑ k, G.A j k*(G.low k*G.E i k) := sum_nonneg fun k _ =>
      mul_nonneg (G.an _ _) (mul_nonneg (by have := G.range_low H.size k; omega) (G.E_nonneg _ _))
    have r := G.mixed_second (G.E i) j
    rw [x,sl,e,show ∑ k, G.E i k = 6 from wi] at r
    change G.act (G.seen i) j = _ - _ - _*G.seen i j + _ + _ - _ at r
    rw [t] at r
    linarith only [p1,dd,r]
  have ne : j ≠ i := by have := H.offset; rintro rfl; omega
  have cn : G.A2 j i = (m:ℤ)-4 := by
    rw [G.A2_eq p,(G.constants).1,(G.constants).2.1,if_neg ne,G.E_symm j i,
      G.symm j i,e,a,show G.x p i = -2 by have := H.offset; unfold low at this; omega,
      show G.x p j = -1 by unfold low at x; omega]
    ring
  have cut := (G.gap6_neighborhood_cut i).2.2
  rw [G.cut_flip,sq,H.five,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at cut
  have b := sum_le_sum (s := univ) fun k _ => H.spill j k
  have c : ∑ k, (if k ∈ G.cleans then (1:ℤ) else 0) = G.cleans.card := by simp
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,c,sum_ite_eq,if_pos (mem_univ i)] at b
  change G.act (G.seen i) j ≤ 3*G.deg j + G.A2 j i + 2*G.q j + _ + _ - G.red i at b
  rw [G.degree,cn,qj,x] at b
  change 4*_ = _ - _ + _ + _*G.red i + _ - _ - _ at cut
  have bd := H.bounds
  rcases bd.2.1 with h1|h1 <;> linarith only [bd.1,h1.1,h1.2,lo,b,cut]

private lemma impossible : False := by
  let f := fun k => if G.low k = 0 then (0:ℤ) else G.E i k
  have sq : (m:ℤ)+1+G.Q p+G.T p ≤ ∑ j, G.E i j^2 := by
    have := H.size
    exact (G.gap6_odd_reduction (by omega)).2.2.2.2.2 i
      (by have := H.offset; unfold low at this; omega)
  have lower : (∑ j, G.E i j^2) ≤ G.w i + ∑ j, f j := by
    unfold w
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := G.E_nonneg i j
    have := H.cap j
    unfold f
    split
    · rename_i h; have := (H.normal j h).1; nlinarith
    nlinarith
  obtain ⟨c,x,z⟩ := G.clean_exists H.size
  have qc : G.q c = 1 := by
    have r := G.row c
    rw [H.five,show G.low c = 0 by simp [low,x]] at r
    omega
  have ca : G.A c i = 0 := by
    have a := single_le_sum (s := univ) (f := fun k => G.A c k * G.low k)
      (fun k _ => mul_nonneg (G.an _ _) (by have := G.range_low H.size k; omega)) (mem_univ i)
    change _ ≤ G.q c at a
    rw [H.offset] at a
    have := G.an c i; omega
  have v := G.clean_neighbourhood c x z i
  rw [ca,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at v
  have pt (k : V) (_ : k ∈ univ) :
      f k ≤ G.E i k - G.A c k * G.E i k + 2*(G.A c k*G.low k) := by
    have := G.range_low H.size k
    have := H.cap k
    have := G.E_nonneg i k
    unfold f
    rcases G.zero_one c k with u|u <;> rw [u] <;> split <;> omega
  have b := sum_le_sum pt
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at b
  change _ ≤ G.w i - _ + 2*G.q c at b
  have := H.bounds.1
  have := H.five
  have := H.size
  have := H.qi
  have wi : G.w i = 6 := by omega
  have sf : ∑ j, f j = 4 := by omega
  have shut (j : V) (ne : i ≠ j) (na : G.A i j = 0) : G.seen j i = 0 := by
    have cut := (G.gap6_neighborhood_cut i).2.2
    rw [G.cut_flip,H.five,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at cut
    have out (k : V) : (if i = k then G.red i else 0) ≤ (1-G.A i k)*G.seen k i := by
      by_cases a : i = k
      · subst k; simp [red,G.loopless]
      rw [if_neg a]
      exact mul_nonneg (by have := G.zero_one i k; omega) (G.row_bound k i).1
    have t := sat out (by
      rw [sum_ite_eq,if_pos (mem_univ i)]
      change 4*_ = _ - _ + _ + _*G.red i + _ - _ - _ at cut
      have size : 7 ≤ (m:ℤ) := by have := H.size; omega
      have q7 := H.bounds.1
      linarith only [cut,q7,lower,wi,sf,size]) j
    simpa [ne,na] using t.symm
  obtain ⟨j,y,e⟩ : ∃ j, G.low j = 0 ∧ G.E i j ≠ 0 := by
    by_contra! h
    have r : ∑ j, f j = G.w i := by
      unfold w
      exact sum_congr rfl fun j _ => by unfold f; split; exact (h j ‹_›).symm; rfl
    omega
  have miss (k : V) (_ : k ∈ univ) : f k ≤ G.A j k * G.E i k +
      2*(G.low k - G.A j k*G.low k) - (if i = k then 4-4*G.A i j else 0) := by
    by_cases ne : i = k
    · subst k
      simp only [f,H.offset,show G.E i i = 0 by simp [E],G.symm j i,if_true]
      split <;> omega
    rw [if_neg ne,sub_zero]
    have := G.range_low H.size k
    have := H.cap k
    have := G.E_nonneg i k
    unfold f
    rcases G.zero_one j k with u|u <;> rw [u] <;> split <;> omega
  have a := sum_le_sum miss
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,sf,G.low_sum,H.five,
    sum_ite_eq,if_pos (mem_univ i)] at a
  change 4 ≤ G.seen i j + 2*(-(-5)-G.q j) - (4-4*G.A i j) at a
  have u := H.normal j y
  have closed := shut j (by have := H.offset; rintro rfl; omega)
  have := G.endpoint i j
  have := G.E_nonneg i j
  have := (G.row_bound j i).1
  have := H.wt j
  have := H.misses j
  have := G.zero_one i j
  have := (G.row_bound i j).1
  omega

end Five

/-- At loss five no vertex can have the second degree offset. -/
theorem five_two_degrees (size : m = 7 ∨ m = 9) (t : G.T p = -5) (i : V) :
    G.x p i = -1 ∨ G.x p i = 0 := by
  have a := G.range_low size i
  have ne : G.low i ≠ 2 := fun h => Five.impossible (G := G) (i := i) ⟨size,t,h⟩
  unfold low at *
  omega

private def thin := univ.filter fun i => G.x p i = -1 ∧ G.w i = 2
private def signSum (i : Option V) := ∑ c ∈ G.cleans, G.borderedAdjacency i (some c)

private lemma sign_energy : ∑ i, G.signSum i ^ 2 = (vN+16)*G.cleans.card := by
  let A := G.borderedAdjacency
  have pair (a : V) (ha : a ∈ G.cleans) (b : V) :
      ∑ i, A i (some a)*A i (some b) = if a = b then vN+16 else 0 := by
    obtain ⟨x,z⟩ := (mem_filter.mp ha).2
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E a)
      (fun j _ => G.E_nonneg a j)).mp z b (mem_univ b)
    have r : G.borderedDeficit (some a) (some b) = 0 := by simp [(G.entries a b).2,x,e]
    have sym (i) : A i (some a) = A (some a) i := (G.border_symm i (some a)).1
    simp_rw [sym]
    change (A*A) (some a) (some b) = _
    unfold A
    rw [G.gap6_bordered_equations.1,r]
    simp
  change ∑ i, (∑ c ∈ G.cleans, A i (some c)) ^ 2 = _
  simp only [pow_two,sum_mul_sum]
  rw [sum_comm]
  have row (a : V) (ha : a ∈ G.cleans) :
      ∑ i, ∑ b ∈ G.cleans, A i (some a)*A i (some b) = vN+16 := by
    rw [sum_comm]
    simp only [pair a ha,sum_ite_eq,if_pos ha]
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul,mul_comm]

private lemma thin_clean (i : V) (hi : i ∈ G.thin) (c : V) (hc : c ∈ G.cleans) :
    G.A c i = 0 ∧ ∀ j, G.E i j ≠ 0 → G.A c j = 1 := by
  obtain ⟨x,w⟩ := (mem_filter.mp hi).2
  obtain ⟨z,e⟩ := (mem_filter.mp hc).2
  have v := G.clean_neighbourhood c z e i
  rw [x,w] at v
  have r : 0 ≤ ∑ j, G.A c j*G.E i j := (G.row_bound i c).1
  have := G.an c i
  refine ⟨by omega,fun j nz => ?_⟩
  have t := sat (f := fun k => G.A c k * G.E i k) (g := G.E i)
    (fun k => mul_le_of_le_one_left (G.E_nonneg i k) (by have := G.zero_one c k; omega))
    (show G.w i ≤ _ by omega) j
  rcases G.zero_one c j with u|u
  · rw [u,zero_mul] at t; exact (nz t.symm).elim
  exact u

/-- A low vertex of deficit two misses every clean vertex, whereas
every vertex carrying any of its deficit sees the entire clean set. -/
theorem clean_thin_bound (size : m = 7 ∨ m = 9) :
    (#{i | G.x p i = 0 ∧ G.w i = 0}) *
      ((#{i | G.x p i = -1 ∧ G.w i = 2})+2) ≤ 4*m+29 := by
  change G.cleans.card * (G.thin.card + 2) ≤ _
  by_cases u : G.thin = ∅
  · rw [u,card_empty]
    have h := G.clean_loss_bounds size
    unfold cleans; omega
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr u
  obtain ⟨b,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ b, G.E a b) ≠ 0 by
    change G.w a ≠ 0; rw [(mem_filter.mp ha).2.2]; decide)
  obtain ⟨c,x,z⟩ := G.clean_exists size
  have hc : c ∈ G.cleans := mem_filter.mpr ⟨mem_univ _,x,z⟩
  have bc (j) (hj : j ∈ G.cleans) := (G.thin_clean a ha j hj).2 b nz
  have nb : b ∉ G.thin := fun h => by have := (G.thin_clean b h c hc).1; have := bc c hc; omega
  let d := (G.cleans.card : ℤ)
  have bd : G.signSum (some b) = d := by
    have t (j) (hj : j ∈ G.cleans) : G.borderedAdjacency (some b) (some j) = 1 := by
      have ne : b ≠ j := by rintro rfl; have := bc b hj; rw [G.loopless] at this; omega
      rw [(G.entries b j).1,G.symm b j,bc j hj,if_neg ne]; decide
    simp [signSum,sum_congr rfl t,d]
  have td (i) (hi : i ∈ G.thin) : G.signSum (some i) = -d := by
    have t (j) (hj : j ∈ G.cleans) : G.borderedAdjacency (some i) (some j) = -1 := by
      have ne : i ≠ j := by
        rintro rfl; have := (mem_filter.mp hi).2.2; have := (mem_filter.mp hj).2.2; omega
      rw [(G.entries i j).1,G.symm i j,(G.thin_clean i hi j hj).1,if_neg ne]; decide
    simp [signSum,sum_congr rfl t,d]
  have pt (j : V) (_ : j ∈ univ) :
      (if j ∈ G.thin then d^2 else 0) + (if b = j then d^2 else 0) ≤ G.signSum (some j)^2 := by
    by_cases v : b = j
    · subst j; simp [nb,bd]
    rw [if_neg v,add_zero]
    split
    · rename_i h; rw [td j h,neg_sq]
    exact sq_nonneg _
  have s := sum_le_sum pt
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ b)] at s
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at s
  have t := G.sign_energy
  have n : G.signSum none = d := by
    have e (i : V) : G.borderedAdjacency none (some i) = 1 := rfl
    simp [signSum,e,d]
  rw [Fintype.sum_option,n] at t
  have dp : 0 < d := by unfold d; exact_mod_cast (card_pos.mpr ⟨c,hc⟩ : 0 < G.cleans.card)
  change _ = (vN+16)*d at t
  have res : d*(G.thin.card+2 : ℤ) ≤ 4*m+29 := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [s,t]
  unfold d at res
  exact_mod_cast res

private def rowEnergy (i : V) := G.w i^2 + (4*G.low i + 2*G.low i^2)*G.w i

private lemma energy_lower (size : m = 7 ∨ m = 9) :
    9*vN - 18*G.T p - G.T p^2 + (vN-27)*G.Q p ≤ ∑ i, G.rowEnergy i := by
  let f := fun j => G.low j^2
  have swap1 := G.swap G.low G.w
  have swap2 := G.swap G.low f
  have su (i) : G.act f i = G.U p i := by simp [act,f,low,U]
  have qt : ∑ i, G.low i^2 = G.Q p := by simp [low,Q]
  have bound : (∑ i, G.low i * G.loss i) ≤ ∑ i, G.low i^2 * G.w i := by
    have b (i j : V) :
        2*(G.low i * (G.E i j*G.low j)) ≤ G.low i^2 * G.E i j + G.low j^2 * G.E j i := by
      rw [G.E_symm j i]
      linarith only [mul_nonneg (sq_nonneg (G.low i - G.low j)) (G.E_nonneg i j)]
    have r := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => b i j
    simp only [sum_add_distrib,← mul_sum] at r
    rw [sum_comm (f := fun i j => G.low j^2 * G.E j i)] at r
    simp only [← mul_sum] at r
    unfold loss mass w
    linarith only [r]
  have step (i : V) (_ : i ∈ univ) :
      G.rowEnergy i =
      (3+G.T p)*G.w i + (3*vN+18+G.T p-4*G.Q p)*G.low i +
      (vN-18-G.T p)*G.low i^2 + 4*(G.low i^2*G.w i) - 4*(G.low i*G.loss i) +
      2*(G.w i*G.act G.low i) - 2*(G.low i*G.act G.w i) +
      2*(G.low i*G.act f i) - 2*(f i*G.act G.low i) := by
    obtain ⟨hb,ha,hh,hc,hl⟩ := G.constants
    have aw : 2*G.act G.w i =
        3*vN+12+vN*G.low i-9*G.low i^2+2*G.low i^3 + G.T p-4*G.Q p+
          2*G.U p i - (7-2*G.low i)*G.w i - 4*G.loss i := by
      unfold act
      rw [G.two_Aw_identity p,hb,ha,hh,hc,hl,G.loss_eq]
      unfold low
      ring
    have row := G.row i
    rw [su i]
    change G.rowEnergy i = _ + 2*(G.w i*G.q i) - _ + _ - 2*(G.low i^2*G.q i)
    unfold rowEnergy
    rcases G.range_low size i with h|h|h <;> rw [h] at row aw ⊢
    all_goals nlinarith only [row,aw,congrArg (G.w i * ·) row]
  have r := sum_congr (s₁ := univ) rfl step
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,G.low_sum,qt,swap1,swap2] at r
  have W : ∑ i, G.w i = 3*(vN-G.Q p) := G.total_mass
  rw [W] at r
  linarith only [r,bound]

private def extra (i : V) :=
  G.w i - 2 + (if i ∈ G.cleans then 2 else 0) -
    (3*G.low i-G.low i^2) + (if i ∈ G.thin then 2 else 0)

private lemma extra_sum : ∑ i, G.extra i =
    vN - 2*G.Q p + 3*G.T p + 2*G.cleans.card + 2*G.thin.card := by
  have qt : ∑ i, G.low i^2 = G.Q p := by simp [low,Q]
  have wt : ∑ i, G.w i = 3*(vN-G.Q p) := G.total_mass
  simp only [extra,sum_add_distrib,sum_sub_distrib,← mul_sum,G.low_sum,qt,wt,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

private lemma levels (size : m = 7 ∨ m = 9) (i : V) :
    (G.low i = 0 ∧ i ∈ G.cleans ∧ G.w i = 0 ∧ G.extra i = 0) ∨
    (G.low i = 0 ∧ i ∉ G.cleans ∧ 2 ≤ G.w i ∧ G.extra i = G.w i-2) ∨
    (G.low i = 1 ∧ i ∉ G.cleans ∧ G.w i = 2 ∧ G.extra i = 0) ∨
    ((G.low i = 1 ∨ G.low i = 2) ∧ i ∉ G.cleans ∧ 4 ≤ G.w i ∧ G.extra i = G.w i-4) := by
  have odd : Odd m := by rcases size with h|h <;> rw [h] <;> decide
  have ev := (G.gap6_odd_deficit_parity odd i).1
  have nn := G.w_nonneg i
  have main := G.gap6_odd_reduction (by omega)
  have d2 (x : G.x p i = -2) : 4 ≤ G.w i := by
    by_contra! h
    have ub (j) (_ : j ∈ univ) : G.E i j^2 ≤ 2*G.E i j := by
      have t : G.E i j ≤ G.w i :=
        single_le_sum (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ j)
      nlinarith only [mul_nonneg (G.E_nonneg i j) (show 0 ≤ 2-G.E i j by omega)]
    have b := sum_le_sum ub
    rw [← mul_sum] at b
    change _ ≤ 2*G.w i at b
    have := main.2.2.2.2.2 i x
    have := G.offset_sums size
    omega
  have d1 := main.2.2.2.2.1 i
  have hc : i ∈ G.cleans ↔ G.low i = 0 ∧ G.w i = 0 := by simp [cleans,low]
  have ht : i ∈ G.thin ↔ G.low i = 1 ∧ G.w i = 2 := by
    simp only [thin,mem_filter,mem_univ,true_and,low]; omega
  have x : G.x p i = -G.low i := by simp [low]
  rw [x] at d1 d2
  simp only [extra,hc,ht]
  rcases G.range_low size i with h|h|h <;> rw [h] at d1 d2 ⊢ <;> split_ifs <;> omega

private lemma energy_upper (size : m = 7 ∨ m = 9) :
    let j := vN - 2*G.Q p + 3*G.T p + 2*G.cleans.card + 2*G.thin.card
    0 ≤ j ∧ (∑ i, G.rowEnergy i) ≤
      4*(vN-G.cleans.card) + 12*(vN-3*G.Q p+2*G.cleans.card) + (j+2)*j +
      6*(-3*G.T p-G.Q p) + 5*(4+j)*(G.Q p+G.T p) := by
  let j := ∑ i, G.extra i
  have nn (i) : 0 ≤ G.extra i := by have := G.levels size i; omega
  have pos : 0 ≤ j := sum_nonneg (s := univ) (fun i _ => nn i)
  have pt (i : V) (_ : i ∈ univ) : G.rowEnergy i ≤
      4 - (if i ∈ G.cleans then 4 else 0) +
      12*(G.w i - 2 + (if i ∈ G.cleans then 2 else 0)) +
      (j+2)*G.extra i + 6*(3*G.low i-G.low i^2) + 5*(4+j)*(G.low i^2-G.low i) := by
    have t : G.extra i ≤ j := single_le_sum (s := univ) (f := G.extra)
      (fun k _ => nn k) (mem_univ i)
    unfold rowEnergy
    rcases G.levels size i with ⟨x,c,w,e⟩|⟨x,c,w,e⟩|⟨x,c,w,e⟩|⟨x,c,w,e⟩
    · simp [x,c,w,e]
    · rw [if_neg c,if_neg c,x,e]
      rw [e] at t
      nlinarith
    · rw [if_neg c,if_neg c,x,w,e]; ring_nf; omega
    rw [if_neg c,if_neg c,e]
    rw [e] at t
    rcases x with x|x <;> rw [x] <;> nlinarith
  have r := sum_le_sum pt
  have qt : ∑ i, G.low i^2 = G.Q p := by simp [low,Q]
  have wt : ∑ i, G.w i = 3*(vN-G.Q p) := G.total_mass
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,G.low_sum,qt,wt,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  push_cast at r
  rw [← G.extra_sum]
  refine ⟨pos,r.trans (le_of_eq ?_)⟩
  unfold j; ring

private lemma energy_arithmetic (n t q c u : ℤ)
    (ord : (n = 41 ∧ c ≤ 11 ∧ t ≤ 15) ∨ (n = 49 ∧ c ≤ 15 ∧ t ≤ 19))
    (floor : 3*q+t ≤ n+3+2*c) (ltq : t ≤ q) (prod : c*(u+2) ≤ n+16)
    (extra : 0 ≤ n-2*q-3*t+2*c+2*u)
    (energy : let j := n-2*q-3*t+2*c+2*u
              0 ≤ 7*n+20*c+t^2-(n+15)*q+(j+2)*j+5*(4+j)*(q-t)) :
    (n = 41 ∧ t ≤ 11) ∨ (n = 49 ∧ t ≤ 13) ∨ (-t)%2 ≠ 1 := by
  by_contra! h
  let j := n-2*q-3*t+2*c+2*u
  have eq : j = n-2*q-3*t+2*c+2*u := rfl
  change 0 ≤ j at extra
  change 0 ≤ 7*n+20*c+t^2-(n+15)*q+(j+2)*j+5*(4+j)*(q-t) at energy
  have ub (a : ℤ) (b : j ≤ a) : 0 ≤ 7*n+20*c+t^2-(n+15)*q+(a+2)*j+5*(4+a)*(q-t) := by
    linarith only [energy,mul_le_mul_of_nonneg_right b extra,
      mul_le_mul_of_nonneg_right b (sub_nonneg.mpr ltq)]
  rcases ord with ⟨rfl,cc,tt⟩|⟨rfl,cc,tt⟩
  · have tl : 13 ≤ t := by omega
    have low : 4 ≤ c := by omega
    have ts := mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr tt)
    by_cases v : c = 4
    · have uu : u ≤ 12 := by rw [v] at prod; omega
      have b := ub 8 (by omega)
      linarith only [ts,b,v,tl,ltq,eq,uu,floor]
    have w : c+u ≤ 14 := by
      by_contra! z
      nlinarith only [prod,mul_nonneg (show 0 ≤ c-5 by omega) (sub_nonneg.mpr cc),
        mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ c+u-15 by omega),low]
    have b := ub 4 (by omega)
    linarith only [ts,b,tl,ltq,eq,w,cc]
  have tl : 15 ≤ t := by omega
  have low : 4 ≤ c := by omega
  have ts := mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr tt)
  by_cases v : c = 4
  · have uu : u ≤ 14 := by rw [v] at prod; omega
    have b := ub 10 (by omega)
    linarith only [ts,b,v,tl,ltq,eq,uu,floor]
  have w : c+u ≤ 17 := by
    by_contra! z
    nlinarith only [prod,mul_nonneg (show 0 ≤ c-5 by omega) (sub_nonneg.mpr cc),
      mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ c+u-18 by omega),low]
  have b := ub 8 (by omega)
  linarith only [ts,b,tl,ltq,eq,w,cc]

/-- Joint restrictions on the loss, squared offsets and the numbers of
clean vertices and weight-two vertices of offset minus one. -/
theorem clean_energy_window (size : m = 7 ∨ m = 9) :
    let h := -G.T p
    let d := G.Q p
    let c : ℤ := ↑(#{i | G.x p i = 0 ∧ G.w i = 0})
    let u : ℤ := ↑(#{i | G.x p i = -1 ∧ G.w i = 2})
    let j := vN-2*d-3*h+2*c+2*u
    0 ≤ j ∧ 0 ≤ 7*vN+20*c+h^2-(vN+15)*d+(j+2)*j+5*(4+j)*(d-h) := by
  have l := G.energy_lower size
  obtain ⟨extra,e⟩ := G.energy_upper size
  unfold cleans thin at extra e
  dsimp only
  exact ⟨by linarith only [extra],by linarith only [e,l]⟩

/-- The two row moments and the clean column norm bound the total loss. -/
theorem odd_loss_bound (size : m = 7 ∨ m = 9) :
    (m = 7 ∧ -G.T p ≤ 11) ∨ (m = 9 ∧ -G.T p ≤ 13) := by
  have b := G.clean_loss_bounds size
  have q := (G.offset_sums size).2.1
  have a := G.clean_thin_bound size
  obtain ⟨extra,e⟩ := G.clean_energy_window size
  have d : (G.cleans.card:ℤ)*((G.thin.card:ℤ)+2) ≤ vN+16 := by
    have h : G.cleans.card * (G.thin.card + 2) ≤ 4*m+29 := a
    have r : (G.cleans.card:ℤ)*((G.thin.card:ℤ)+2) ≤ 4*(m:ℤ)+29 := by exact_mod_cast h
    linarith only [r]
  have v := energy_arithmetic vN (-G.T p) (G.Q p) G.cleans.card G.thin.card
    (by unfold cleans; omega) (by unfold cleans; omega) q d extra e
  omega

namespace Triple
variable {G : BookGraph (4*m+13) m (m+6)} (H : Triple G)
include H

omit H in
private lemma low_pair (i j : V) (x : G.low i = 1) (y : G.low j = 1) :
    G.seen j i = G.seen i j + G.q j - G.q i := by
  have a := G.commutator_eq p i j
  rw [sum_sub_distrib,show G.x p i = -1 by unfold low at x; omega,
    show G.x p j = -1 by unfold low at y; omega,sub_self,zero_mul,add_zero] at a
  simp_rw [fun k => G.E_symm k j,fun k => G.symm k j,fun k => mul_comm (G.E i k) (G.A j k)] at a
  rw [G.count_eq,G.count_eq]
  unfold seen act
  linarith only [a]

private lemma low_cut (i : V) (x : G.low i = 1) :
    ∑ j, (1-G.A i j)*G.seen j i =
      (∑ j, G.E i j^2) + 3*G.red i - G.w i := by
  have sq : G.Q p = 3 := by
    have e (k) : G.x p k ^ 2 = G.low k := by
      have := H.bit k
      unfold low at *
      rcases this with z|z <;> nlinarith
    simp only [Q,e,H.total]
  have cut := (G.gap6_neighborhood_cut i).2.2
  rw [G.cut_flip,sq,H.three,show G.x p i = -1 by unfold low at x; omega] at cut
  unfold red seen act
  unfold seen act at cut
  linarith only [cut]

-- For an isolated low vertex the cut must contain the entire contribution
-- of the three low rows. Comparing that contribution with the squared
-- deficit forces the other two low vertices to be nonadjacent as well.
private lemma isolated (i : V) (x : G.low i = 1) (q : G.q i = 0) : False := by
  have wi : G.w i = 2 := by have := H.wt i; omega
  have dis (k : V) : G.A i k + G.low k ≤ 1 := by
    have t := single_le_sum (s := univ) (f := fun r => G.A i r * G.low r)
      (fun r _ => mul_nonneg (G.an _ _) (H.nn r)) (mem_univ k)
    change _ ≤ G.q i at t
    rcases G.zero_one i k with u|u <;> rw [u] at t ⊢ <;> have := H.bit k <;> omega
  have pt (j : V) (_ : j ∈ univ) :
      G.low j * G.seen i j + G.low j * G.q j ≤ (1-G.A i j)*G.seen j i := by
    rcases H.bit j with y|y
    · simp only [y,zero_mul,add_zero]
      exact mul_nonneg (by have := G.zero_one i j; omega) (G.row_bound j i).1
    have a : G.A i j = 0 := by have := dis j; have := G.an i j; omega
    rw [low_pair i j x y,y,q,a]; omega
  have a := sum_le_sum pt
  rw [sum_add_distrib,H.low_cut i x] at a
  have ex : (∑ j, G.low j * G.seen i j) = ∑ j, G.E i j * G.q j :=
    G.swap G.low (G.E i)
  rw [ex] at a
  have bound (j : V) (_ : j ∈ univ) :
      G.E i j^2 + 3*(G.A i j*G.E i j) - G.E i j ≤ G.E i j*G.q j := by
    by_cases z : G.E i j = 0
    · simp [z]
    have ej : 0 < G.E i j := by have := G.E_nonneg i j; omega
    have y : G.low j = 0 := by
      rcases H.bit j with u|u
      · exact u
      have := H.part j i u
      rw [G.E_symm j i] at this
      have := H.internal i x
      omega
    have wj := H.wt j
    have di : G.E i j ≤ 2 := by
      rw [← wi]
      exact single_le_sum (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ j)
    have dj := G.endpoint i j
    have := (G.row_bound j i).1
    have := (G.row_bound i j).1
    rcases G.zero_one i j with u|u
    · rw [u]
      have h : 1 ≤ G.q j := by omega
      nlinarith only [h,di,ej]
    have b := G.cross i j x y
    have h := H.count j
    have step : G.E i j = 1 ∧ G.q j = 3 := by omega
    rw [u,step.1,step.2]; decide
  have b := sum_le_sum bound
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at b
  change _ + 3*G.red i - G.w i ≤ _ at b
  obtain ⟨j,k,hj,hk,aj⟩ := G.three_low_edge H.size H.three
  have yj : G.low j = 1 := by simp [low,hj]
  have yk : G.low k = 1 := by simp [low,hk]
  have v := single_le_sum (s := univ) (f := fun r => G.A j r * G.low r)
    (fun r _ => mul_nonneg (G.an _ _) (H.nn r)) (mem_univ k)
  change _ ≤ G.q j at v
  rw [aj,yk] at v
  have u := single_le_sum (s := univ) (f := fun r => G.low r * G.q r)
    (fun r _ => mul_nonneg (H.nn r) (H.count r).1) (mem_univ j)
  rw [yj] at u
  omega

end Triple

/-- At loss three the lower degree class induces a path or a triangle. -/
theorem three_no_isolated (size : m = 7 ∨ m = 9) (t : G.T p = -3) (i : V)
    (x : G.x p i = -1) :
    (G.S p i = -1 ∧ G.w i = 4) ∨ (G.S p i = -2 ∧ G.w i = 6) := by
  have H : Triple G := ⟨by omega,t,G.clean_exists size⟩
  have y : G.low i = 1 := by simp [low,x]
  have := H.wt i
  have a := H.misses i i y
  rw [G.loopless] at a
  have := H.count i
  have ne : G.q i ≠ 0 := H.isolated i y
  have := G.count_eq i
  omega

namespace CleanSpectrum
noncomputable section
open Matrix

-- A pair of polynomial bounds for the sign on the two spectral intervals.
private lemma remainder (s t k : ℝ) (ss : s^2 = 57) (sl : 7.5498 ≤ s)
    (su : s ≤ 7.55) (tl : 4 ≤ t) (tu : t ≤ 9) (eq : 4*k = 57-t^2) :
    1405*k^2 ≤ 114000*s-114000*t-4000*(t*k) ∧
    114000*s-114000*t-4000*(t*k) ≤ 2300*k^2 := by
  have v : (114000*s-114000*t-4000*(t*k))*(s+t)^2 = 16000*(2*s+t)*k^2 := by
    rw [show k = (s^2-t^2)/4 by linarith,show (114000:ℝ) = 2000*s^2 by linarith]
    ring
  have p1 : 0 < (s+t)^2 := pow_pos (by linarith) _
  have a : 1405*(s+t)^2 ≤ 16000*(2*s+t) := by
    nlinarith only [sl,tu,mul_nonneg (show 0 ≤ 16.55-(s+t) by linarith)
      (show 0 ≤ s+t by linarith)]
  have b : 16000*(2*s+t) ≤ 2300*(s+t)^2 := by
    nlinarith only [su,tl,mul_nonneg (show 0 ≤ s+t-11.5498 by linarith)
      (show 0 ≤ s+t by linarith)]
  constructor <;> apply le_of_mul_le_mul_right _ p1
  · linarith only [v,mul_le_mul_of_nonneg_right a (sq_nonneg k)]
  linarith only [v,mul_le_mul_of_nonneg_right b (sq_nonneg k)]

private lemma envelope (s x k : ℝ) (ss : s^2 = 57) (sl : 7.5498 ≤ s) (su : s ≤ 7.55)
    (range : 16 ≤ x^2 ∧ x^2 ≤ 81) (eq : 4*k = 57-x^2) :
    let y := 114000*s*(if 0 ≤ x then 1 else -1)
    114000*x+4000*(x*k)+285*(x*k^2)-1160*k^2 ≤ y ∧
    y ≤ 114000*x+4000*(x*k)+2300*k^2 := by
  dsimp only
  split
  · have l : 4 ≤ x := by nlinarith [range.1]
    have u : x ≤ 9 := by nlinarith [range.2]
    have t := remainder s x k ss sl su l u eq
    constructor <;> linarith only [t.1,t.2,mul_le_mul_of_nonneg_right u (sq_nonneg k)]
  have l : 4 ≤ -x := by nlinarith [range.1]
  have u : -x ≤ 9 := by nlinarith [range.2]
  have t := remainder s (-x) k ss sl su l u (by linarith)
  constructor <;> linarith only [t.1,t.2,mul_le_mul_of_nonneg_right l (sq_nonneg k),sq_nonneg k]

private lemma signature_bounds {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (sym : B.IsHermitian) (even : Even (Fintype.card ι))
    (s c a b d : ℝ)
    (square : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (rows : ∀ i, (∑ j, K i j) ≤ 10 ∧ (∑ j, K i j) - 2*K i i ≤ 6)
    (point : ∀ x k : ℝ, (s^2-40 ≤ x^2 ∧ x^2 ≤ s^2+24) → 4*k = s^2-x^2 →
      let y := c*s*(if 0 ≤ x then 1 else -1)
      c*x+4000*(x*k)+a*(x*k^2)-b*k^2 ≤ y ∧ y ≤ c*x+4000*(x*k)+d*k^2) :
    ∃ z : ℤ,
      c*B.trace+4000*(B*K).trace+a*(B*(K*K)).trace-b*(K*K).trace ≤ c*s*(2*(z:ℝ)) ∧
      c*s*(2*(z:ℝ)) ≤ c*B.trace+4000*(B*K).trace+d*(K*K).trace := by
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
    simp only [square,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
      mul_assoc,← mul_sum] at e
    rw [Matrix.mul_apply]
    dsimp [k]
    linarith only [e]
  have range (j) : s^2-40 ≤ l j ^ 2 ∧ l j ^ 2 ≤ s^2+24 := by
    obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => |U i j|) univ_nonempty
    have pos : 0 < |U i j| := by
      by_contra! h
      have nz := (WithLp.ofLp_eq_zero 2).ne.mpr (sym.eigenvectorBasis.orthonormal.ne_zero j)
      apply nz
      funext ind
      change U ind j = 0
      exact abs_nonpos_iff.mp ((mx ind (mem_univ _)).trans h)
    have pt (ind) (_ : ind ∈ univ) :
        |K i ind * U ind j - (if i = ind then K i i * U i j else 0)| ≤
        (K i ind - (if i = ind then K i i else 0)) * |U i j| := by
      by_cases e : i = ind
      · subst ind; simp
      simp only [if_neg e,sub_zero,abs_mul,abs_of_nonneg (off i ind e)]
      exact mul_le_mul_of_nonneg_left (mx ind (mem_univ _)) (off i ind e)
    have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum pt)
    rw [sum_sub_distrib,sum_ite_eq,if_pos (mem_univ i),← sum_mul,sum_sub_distrib,
      sum_ite_eq,if_pos (mem_univ i)] at b
    change |(K*U) i j - _| ≤ _ at b
    rw [ku,mul_comm (K i i),← mul_sub,abs_mul,mul_comm |U i j|] at b
    have r := abs_le.mp (le_of_mul_le_mul_right b pos)
    dsimp [k] at r
    constructor <;> linarith only [r.1,r.2,(rows i).1,(rows i).2]
  have tr (M : Matrix ι ι ℝ) (f : ι → ℝ) (e : ∀ i j, (M*U) i j = U i j*f j) :
      M.trace = ∑ j, f j := by
    have u : star U * U = 1 := Unitary.coe_star_mul_self _
    have v : U * star U = 1 := Unitary.coe_mul_star_self _
    have ind : M*U = U*diagonal f := by ext i j; rw [e,mul_diagonal]
    calc
      M.trace = (star U * (M*U)).trace := by rw [trace_mul_cycle',← Matrix.mul_assoc,v,Matrix.one_mul]
      _ = _ := by rw [ind,← Matrix.mul_assoc,u,Matrix.one_mul,trace_diagonal]
  have prod (M L : Matrix ι ι ℝ) (f g : ι → ℝ)
      (e : ∀ i j, (M*U) i j = U i j*f j) (d : ∀ i j, (L*U) i j = U i j*g j) (i j) :
      (M*L*U) i j = U i j*(f j*g j) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [d,← mul_assoc,← sum_mul]
    change (M*U) i j * g j = _
    rw [e]
  have kk (i j) : (K*K*U) i j = U i j*k j^2 := by rw [prod K K k k ku ku, pow_two]
  let f := fun j => if 0 ≤ l j then (1 : ℝ) else -1
  obtain ⟨r,rr⟩ := even
  let ind := fun j => if 0 ≤ l j then (1 : ℤ) else 0
  have cnt : 2*((((∑ j, ind j) - (r : ℤ)) : ℤ) : ℝ) = ∑ j, f j := by
    have e (j) : f j = 2*(ind j : ℝ)-1 := by unfold f ind; split <;> norm_num
    simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,rr,nsmul_eq_mul]
    push_cast; ring
  unfold f at cnt
  have lo := sum_le_sum (s := univ) fun j _ => (point (l j) (k j) (range j) (by unfold k; ring)).1
  have hi := sum_le_sum (s := univ) fun j _ => (point (l j) (k j) (range j) (by unfold k; ring)).2
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← cnt,← tr B l bu,
    ← tr (B*K) (fun j => l j*k j) (prod B K l k bu ku),
    ← tr (B*(K*K)) (fun j => l j*k j^2) (prod B (K*K) l (fun j => k j^2) bu kk),
    ← tr (K*K) (fun j => k j^2) kk] at lo hi
  exact ⟨_,lo,hi⟩

private lemma impossible41 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (sym : B.IsHermitian) (even : Even (Fintype.card ι))
    (square : ∀ i j, (B*B) i j = (if i = j then 57 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (rows : ∀ i, (∑ j, K i j) ≤ 10 ∧ (∑ j, K i j) - 2*K i i ≤ 6)
    (tb : B.trace = 156) (mix : -96 ≤ (B*K).trace ∧ (B*K).trace ≤ 132)
    (norm : 156 ≤ (K*K).trace ∧ (K*K).trace ≤ 270)
    (third : 5*(K*K).trace - 780 ≤ (B*(K*K)).trace) : False := by
  let s := Real.sqrt 57
  have ss : s^2 = 57 := Real.sq_sqrt (by norm_num)
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have sl : 7.5498 ≤ s := by nlinarith
  have su : s ≤ 7.55 := by nlinarith
  have sq (i j) : (B*B) i j = (if i = j then s^2 else 0) - 4*K i j := by rw [ss,square]
  obtain ⟨z,lo,hi⟩ := signature_bounds B K sym even s 114000 285 1160 2300 sq off rows
    (fun x k r e => envelope s x k ss sl su (by constructor <;> linarith only [ss,r.1,r.2])
      (by linarith only [ss,e]))
  rcases le_or_gt z 10 with left|right
  · have ub : (↑z : ℝ) ≤ 10 := by exact_mod_cast left
    linarith only [lo,tb,mix.1,norm.1,third,su,mul_le_mul_of_nonneg_left ub sp]
  have lb : 11 ≤ (↑z : ℝ) := by
    exact_mod_cast (show 11 ≤ z by omega)
  linarith only [hi,tb,mix.2,norm.2,sl,mul_le_mul_of_nonneg_left lb sp]

private lemma remainder49 (s t k : ℝ) (ss : s^2 = 65) (sl : 8.0622 ≤ s)
    (su : s ≤ 8.063) (tl : 5 ≤ t) (eq : 4*k = s^2-t^2) :
    0 ≤ 130000*s-130000*t-4000*(t*k) ∧
    130000*s-130000*t-4000*(t*k) ≤ 1982*k^2 := by
  have v : (130000*s-130000*t-4000*(t*k))*(s+t)^2 = 16000*(2*s+t)*k^2 := by
    rw [show k = (s^2-t^2)/4 by linarith,show (130000:ℝ) = 2000*s^2 by linarith]
    ring
  have p1 : 0 < (s+t)^2 := pow_pos (by linarith) _
  have b : 16000*(2*s+t) ≤ 1982*(s+t)^2 := by
    nlinarith only [su,tl,mul_nonneg (show 0 ≤ s+t-13.0622 by linarith)
      (show 0 ≤ s+t by linarith)]
  constructor <;> apply le_of_mul_le_mul_right _ p1
  · rw [zero_mul,v]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith only [v,mul_le_mul_of_nonneg_right b (sq_nonneg k)]

private lemma mixed49 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (sym : B.IsHermitian) (even : Even (Fintype.card ι))
    (square : ∀ i j, (B*B) i j = (if i = j then 65 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (rows : ∀ i, (∑ j, K i j) ≤ 10 ∧ (∑ j, K i j) - 2*K i i ≤ 6)
    (tb : B.trace = 188) (mix : -120 ≤ (B*K).trace)
    (norm : (K*K).trace ≤ 318) :
    714000 ≤ 4000*(B*K).trace + 1982*(K*K).trace := by
  let s := Real.sqrt 65
  have ss : s^2 = 65 := Real.sq_sqrt (by norm_num)
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have sl : 8.0622 ≤ s := by nlinarith
  have su : s ≤ 8.063 := by nlinarith
  have sq (i j) : (B*B) i j = (if i = j then s^2 else 0) - 4*K i j := by rw [ss,square]
  obtain ⟨z,lo,hi⟩ := signature_bounds B K sym even s 130000 0 1982 1982 sq off rows (by
    intro x k r e
    dsimp only
    split
    · have h := remainder49 s x k ss sl su (by nlinarith [r.1]) e
      constructor <;> linarith only [h.1,h.2,sq_nonneg k]
    have h := remainder49 s (-x) k ss sl su (by nlinarith [r.1]) (by linarith)
    constructor <;> linarith only [h.1,h.2,sq_nonneg k])
  rcases le_or_gt z 11 with left|right
  · have ub : (z : ℝ) ≤ 11 := by exact_mod_cast left
    linarith only [lo,tb,mix,norm,su,mul_le_mul_of_nonneg_left ub sp]
  have lb : 12 ≤ (z : ℝ) := by exact_mod_cast (show 12 ≤ z by omega)
  linarith only [hi,tb,sl,mul_le_mul_of_nonneg_left lb sp]

end
end CleanSpectrum

private def sqRow (i : V) := ∑ j, G.E i j ^ 2
private def tailSum (i : Option V) := ∑ j, G.borderedDeficit i (some j)
private def tailSq (i : Option V) := ∑ j, G.borderedDeficit i (some j)^2
private def charge (i : Option V) :=
  7*G.borderedDeficit i none ^ 2 - 2*G.borderedDeficit i none*G.tailSum i + G.tailSum i^2

namespace Triple
variable {G : BookGraph (4*m+13) m (m+6)} (H : Triple G)
include H

private lemma wmax (i : V) : G.w i ≤ 6 := by
  have := H.wt i
  have := H.count i
  have b := H.misses i i
  rw [G.loopless] at b
  have := H.bit i
  omega

private lemma q3 : G.Q p = 3 := by
  have f (i) : G.x p i ^ 2 = G.low i := by
    have := H.bit i
    unfold low at *
    rcases this with z|z <;> nlinarith
  simp only [Q,f,H.total]

private lemma second : ∑ i, G.w i^2 ≤ 12*vN-48 := by
  have a := G.swap G.low G.w
  have u (i : V) (_ : i ∈ univ) :
      G.w i^2 ≤ 2*(G.w i * G.act G.low i) - 2*(G.low i * G.act G.w i) + (4*vN-16)*G.low i := by
    have e := H.wt i
    change G.w i ^ 2 ≤ 2*(G.w i*G.q i) - _ + _
    rcases H.bit i with y|y
    · rw [y] at e ⊢
      rw [e]; ring_nf; exact le_rfl
    have r := G.twice G.low 1 (fun j nz => (H.bit j).resolve_left nz) i
    change G.act G.q i = _ - _ * G.q i + _ - G.loss i at r
    rw [H.total,y] at r
    have t : G.act G.w i = 2*G.q i + 2*G.act G.q i := by
      unfold q act
      simp only [H.wt,q,act,mul_add,mul_left_comm _ (2:ℤ),sum_add_distrib,← mul_sum]
    rw [y] at e ⊢
    rw [t,r]
    nlinarith only [e,H.loss_nonneg i,H.count i]
  have b := sum_le_sum u
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,a,H.total] at b
  linarith only [b]

private lemma square_bounds (i : V) :
    G.w i ≤ G.sqRow i ∧ 2*G.sqRow i ≤ G.w i^2 + 4*G.low i := by
  constructor
  · unfold w sqRow
    exact sum_le_sum fun j _ => by
      rcases le_or_gt (G.E i j) 0 with h|h <;> nlinarith
  obtain ⟨c,x,z⟩ := H.clean
  rcases H.bit i with y|y
  · have u := (G.clean_normal_capacity c x z i (by unfold low at y; omega)).2
    have b := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_right (u j) (G.E_nonneg i j)
    simp only [mul_assoc,← pow_two,← mul_sum] at b
    change 2*G.sqRow i ≤ G.w i * G.w i at b
    rw [y]; linarith only [b]
  have xi : G.x p i = -1 := by unfold low at y; omega
  have v := G.clean_neighbourhood c x z i
  rw [xi,((G.three_clean_internal H.size H.three c x z).1 i xi).1] at v
  let f := fun j => G.A c j*G.E i j
  let g := fun j => (1-G.A c j)*G.E i j
  have nf (j) : 0 ≤ f j := mul_nonneg (G.an _ _) (G.E_nonneg _ _)
  have ng (j) : 0 ≤ g j := mul_nonneg (by have := G.zero_one c j; omega) (G.E_nonneg _ _)
  have b (j) (_ : j ∈ univ) : G.E i j^2 ≤ (∑ k, f k)*f j + (∑ k, g k)*g j := by
    have a := mul_le_mul_of_nonneg_right (single_le_sum (s := univ) (f := f)
      (fun k _ => nf k) (mem_univ j)) (nf j)
    have d := mul_le_mul_of_nonneg_right (single_le_sum (s := univ) (f := g)
      (fun k _ => ng k) (mem_univ j)) (ng j)
    have e : G.E i j^2 = f j*f j + g j*g j := by
      unfold f g; rcases G.zero_one c j with t|t <;> rw [t] <;> ring
    exact e.le.trans (add_le_add a d)
  have a := sum_le_sum b
  rw [sum_add_distrib,← mul_sum,← mul_sum] at a
  change G.sqRow i ≤ _ at a
  have gsum : ∑ k, g k = G.w i - ∑ k, f k := by
    simp [f,g,sub_mul,sum_sub_distrib,w]
  rw [gsum] at a
  change 2*(∑ k, f k) = _ at v
  rw [y]
  nlinarith only [v,a,congrArg ((∑ k, f k)* ·) v,congrArg (G.w i * ·) v]

private lemma totals :
    (∑ i, G.w i) = 3*vN-9 ∧ 3*vN-9 ≤ (∑ i, G.sqRow i) ∧ (∑ i, G.sqRow i) ≤ 6*vN-18 := by
  have w : ∑ i, G.w i = 3*vN-9 := by
    change G.W = _
    rw [G.total_mass,H.q3]; omega
  have a := sum_le_sum (s := univ) fun i _ => (H.square_bounds i).1
  have b := sum_le_sum (s := univ) fun i _ => (H.square_bounds i).2
  rw [sum_add_distrib,← mul_sum,← mul_sum,H.total] at b
  have := H.second
  omega

private lemma diagK (i : V) : G.borderedDeficit (some i) (some i) = 3*G.low i := by
  rw [(G.border_diag i).2]
  have := H.bit i
  unfold low at *
  rcases this with t|t <;> nlinarith

private lemma kk (i j : V) :
    G.borderedDeficit (some i) (some j) = G.E i j + (if i = j then 3*G.low i else 0) := by
  by_cases a : i = j
  · subst j; simp [H.diagK,show G.E i i = 0 by simp [E]]
  simp [a,(G.entries i j).2]

private lemma nnK (i j : Option V) : 0 ≤ G.borderedDeficit i j := by
  cases i with
  | none =>
    cases j with
    | none => exact (by decide : (0:ℤ) ≤ 3)
    | some j => exact H.nn j
  | some i =>
    cases j with
    | none => exact H.nn i
    | some j => rw [H.kk]; split <;> have := H.nn i <;> have := G.E_nonneg i j <;> omega

private lemma tails (i : V) :
    G.tailSum (some i) = G.w i+3*G.low i ∧
    G.tailSq (some i) = G.sqRow i+9*G.low i := by
  have sq (j) : G.borderedDeficit (some i) (some j)^2 =
      G.E i j^2 + (if i = j then 9*G.low i else 0) := by
    rw [H.kk]; split
    · subst j
      rw [show G.E i i = 0 by simp [E]]
      rcases H.bit i with a|a <;> rw [a] <;> decide
    simp
  constructor
  · simp [tailSum,H.kk,sum_add_distrib,w]
  simp [tailSq,sq,sum_add_distrib,sqRow]

private lemma rows (i : Option V) :
    (∑ j, G.borderedDeficit i j) ≤ 10 ∧
    (∑ j, G.borderedDeficit i j) - 2*G.borderedDeficit i i ≤ 6 := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    change 3 + (∑ j, G.low j) ≤ 10 ∧ 3 + (∑ j, G.low j) - 2*3 ≤ 6
    rw [H.total]; decide
  | some i =>
    change G.low i + G.tailSum (some i) ≤ 10 ∧
      G.low i + G.tailSum (some i) - 2*G.borderedDeficit (some i) (some i) ≤ 6
    rw [(H.tails i).1,H.diagK]
    have := H.bit i; have := H.wmax i; omega

private lemma normK :
    3*vN+33 ≤ (G.borderedDeficit * G.borderedDeficit).trace ∧
    (G.borderedDeficit * G.borderedDeficit).trace ≤ 6*vN+24 := by
  let K := G.borderedDeficit
  have row (i) : (K*K) i i = K i none^2 + G.tailSq i := by
    rw [Matrix.mul_apply,Fintype.sum_option]
    have sym (k) : K k i = K i k := (G.border_symm k i).2
    simp only [sym,← pow_two]; rfl
  have n : (K*K) none none = 12 := by
    rw [row]
    change (3:ℤ)^2 + (∑ i, G.low i ^ 2) = 12
    rw [show (∑ i, G.low i ^ 2) = G.Q p by simp [low,Q],H.q3]; decide
  have a (i) : (K*K) (some i) (some i) = G.sqRow i+10*G.low i := by
    rw [row,(H.tails i).2]
    change G.low i^2 + _ = _
    rcases H.bit i with t|t <;> rw [t] <;> ring
  change 3*vN+33 ≤ (K*K).trace ∧ (K*K).trace ≤ 6*vN+24
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_option,n,a,sum_add_distrib,
    ← mul_sum,H.total]
  have := H.totals
  omega

private lemma mixed :
    (G.borderedAdjacency * G.borderedDeficit).trace = 27-3*vN+2*(∑ i, G.red i) := by
  let B := G.borderedAdjacency
  let K := G.borderedDeficit
  have n : (B*K) none none = -3 := by
    rw [Matrix.mul_apply,Fintype.sum_option]
    change (-2:ℤ)*3 + (∑ i, 1*G.low i) = -3
    simp only [one_mul,H.total]; decide
  have row (i) : (B*K) (some i) (some i) = 7*G.low i + (2*G.red i-G.w i) := by
    have e (j) : B (some i) (some j)*K (some j) (some i) =
        2*(G.A i j*G.E i j) - G.E i j + (if i = j then 6*G.low i else 0) := by
      unfold B K
      by_cases v : i = j
      · subst j
        rw [(G.border_diag i).1,H.diagK,if_pos rfl,show G.E i i = 0 by simp [E]]
        rw [show G.x p i = -G.low i by simp [low]]
        rcases H.bit i with t|t <;> rw [t] <;> ring
      rw [(G.border_symm (some j) (some i)).2,H.kk,(G.entries i j).1,if_neg v,if_neg v,if_neg v]
      ring
    rw [Matrix.mul_apply,Fintype.sum_option]
    simp only [e,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum]
    change 1*G.low i + (2*G.red i - G.w i + 6*G.low i) = _
    ring
  change (B*K).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_option,n,row,sum_add_distrib,
    sum_sub_distrib,← mul_sum,H.total]
  have := H.totals
  omega

private lemma charges (hm : m = 7) :
    ∑ i, G.charge i ≤ 600 := by
  have n : G.charge none = 54 := by
    have t : G.tailSum none = 3 := H.total
    unfold charge; rw [t]; exact (by decide : (7:ℤ)*3^2-2*3*3+3^2 = 54)
  have f (i : V) (_ : i ∈ univ) :
      G.charge (some i) ≤ 34*G.low i + G.w i^2 := by
    unfold charge
    rw [(H.tails i).1]
    change 7*G.low i^2 - 2*G.low i*(G.w i+3*G.low i) + _ ≤ _
    have := H.wmax i
    rcases H.bit i with x|x <;> rw [x] <;> linarith
  have a := sum_le_sum f
  rw [sum_add_distrib,← mul_sum,H.total] at a
  rw [Fintype.sum_option,n]
  have := H.second
  omega

private lemma weightedSq : (∑ i, ∑ j : V, G.low j*G.borderedDeficit i (some j)^2) ≤ 90 := by
  have f (j : V) (_ : j ∈ univ) :
      (∑ i, G.low j*G.borderedDeficit i (some j)^2) ≤ 30*G.low j := by
    have sym (k) : G.borderedDeficit k (some j) = G.borderedDeficit (some j) k :=
      (G.border_symm k (some j)).2
    rw [← mul_sum]
    simp_rw [sym]
    rw [Fintype.sum_option]
    change G.low j * (G.low j^2 + G.tailSq (some j)) ≤ _
    rw [(H.tails j).2]
    rcases H.bit j with y|y
    · simp [y]
    rw [y]
    have := H.wmax j
    have := G.w_nonneg j
    have a := (H.square_bounds j).2
    rw [y] at a
    nlinarith
  rw [sum_comm]
  have t := sum_le_sum f
  rw [← mul_sum,H.total] at t
  exact t

private lemma quadratic (i : Option V) :
    let K := G.borderedDeficit
    let B := G.borderedAdjacency
    5*(K*K) i i - G.charge i - 2*(∑ j : V, G.low j*K i (some j)^2) ≤ (K*B*K) i i := by
  let K := G.borderedDeficit
  let B := G.borderedAdjacency
  let f := fun j => K i (some j)
  let a := K i none
  let t := ∑ j, f j
  have row (j : V) : a - t + (5-2*G.low j)*f j ≤ (K*B) i (some j) := by
    have g (k : V) (_ : k ∈ univ) :
        (if k = j then (5-2*G.low j)*f k else 0) - f k ≤ f k*B (some k) (some j) := by
      have z := mul_nonneg (show 0 ≤ f k from H.nnK _ _) (G.an k j)
      unfold B
      rw [(G.entries k j).1]
      unfold low
      split_ifs with h
      · subst k; linarith only [z]
      linarith only [z]
    have r := sum_le_sum g
    rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ j)] at r
    rw [Matrix.mul_apply,Fintype.sum_option]
    change a - t + _ ≤ a*1 + ∑ k, f k*B (some k) (some j)
    change _ - t ≤ _ at r
    linarith only [r]
  have pt (j : V) (_ : j ∈ univ) :
      (a-t)*f j + 5*f j^2 - 2*(G.low j*f j^2) ≤ (K*B) i (some j)*K (some j) i := by
    rw [show K (some j) i = f j from (G.border_symm _ _).2]
    linarith only [mul_le_mul_of_nonneg_right (row j) (show 0 ≤ f j from H.nnK _ _)]
  have l := sum_le_sum pt
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at l
  have n : (K*B) i none = -2*a+t := by
    rw [Matrix.mul_apply,Fintype.sum_option]
    change a*(-2) + (∑ j, f j*1) = _
    simp only [mul_one,t]; ring
  have d : (K*K) i i = a^2 + ∑ j, f j^2 := by
    rw [Matrix.mul_apply,Fintype.sum_option]
    have sy (k) : K k i = K i k := (G.border_symm _ _).2
    simp only [sy,← pow_two]; rfl
  change 5*(K*K) i i - (7*a^2-2*a*t+t^2) - 2*(∑ j, G.low j*f j^2) ≤ (K*B*K) i i
  rw [d,Matrix.mul_apply,Fintype.sum_option,n,show K none i = a from (G.border_symm _ _).2]
  unfold t at *
  linarith only [l]

private lemma third (hm : m = 7) :
    let K := G.borderedDeficit
    5*(K*K).trace - 780 ≤ (G.borderedAdjacency*(K*K)).trace := by
  let K := G.borderedDeficit
  let B := G.borderedAdjacency
  have b := sum_le_sum (s := univ) (fun i _ => H.quadratic i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at b
  change 5*(K*K).trace - (∑ i, G.charge i) -
      2*(∑ i, ∑ j : V, G.low j*G.borderedDeficit i (some j)^2) ≤ (K*B*K).trace at b
  change 5*(K*K).trace - 780 ≤ (B*(K*K)).trace
  rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle B K K]
  linarith only [b,H.weightedSq,H.charges hm]

private lemma sign_cases :
    (m = 7 → False) ∧ (m = 9 →
      1194000 ≤ 8000*(∑ i, G.red i) + 1982*(G.borderedDeficit * G.borderedDeficit).trace) := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  let f := Int.castRingHom ℝ
  have herm : (A.map f).IsHermitian := by
    ext i j; simp [A,f,Matrix.conjTranspose_apply,(G.border_symm j i).1]
  have tr (M : Matrix (Option V) (Option V) ℤ) : (M.map f).trace = (M.trace:ℝ) := by
    simp [Matrix.trace,f]
  have sq (i j) : (A.map f * A.map f) i j =
      (if i = j then (↑(vN+16) : ℝ) else 0) - 4*D.map f i j := by
    rw [← Matrix.map_mul]
    simp [A,D,G.gap6_bordered_equations.1,f]
  have off (i j) (_ : i ≠ j) : 0 ≤ D.map f i j := by
    change 0 ≤ (G.borderedDeficit i j : ℝ)
    exact_mod_cast H.nnK i j
  have rows (i) : (∑ j, D.map f i j) ≤ 10 ∧ (∑ j, D.map f i j) - 2*D.map f i i ≤ 6 := by
    simp only [Matrix.map_apply,f,Int.coe_castRingHom,D]
    exact_mod_cast H.rows i
  have even : Even (Fintype.card (Option V)) := by
    simp only [Fintype.card_option,Fintype.card_fin]; exact ⟨2*m+7,by omega⟩
  have a : ∑ i, G.red i ≤ ∑ i, G.w i := sum_le_sum fun i _ => (G.row_bound i i).2
  have b : 0 ≤ ∑ i, G.red i := sum_nonneg fun i _ => (G.row_bound i i).1
  have w := H.totals
  have n := H.normK
  have r := H.mixed
  have t := G.border_traces.1
  rw [H.three] at t
  change (A*D).trace = _ at r
  change A.trace = _ at t
  change _ ≤ (D*D).trace ∧ (D*D).trace ≤ _ at n
  constructor <;> intro hm
  · have s : (↑(vN+16) : ℝ) = 57 := by norm_num [hm]
    simp only [s] at sq
    apply CleanSpectrum.impossible41 (A.map f) (D.map f) herm even sq off rows
    · rw [tr]; exact_mod_cast (show A.trace = 156 by omega)
    · rw [← Matrix.map_mul,tr]
      exact_mod_cast (show -96 ≤ (A*D).trace ∧ (A*D).trace ≤ 132 by omega)
    · rw [← Matrix.map_mul,tr]
      exact_mod_cast (show 156 ≤ (D*D).trace ∧ (D*D).trace ≤ 270 by omega)
    rw [← Matrix.map_mul,← Matrix.map_mul,tr,tr]
    exact_mod_cast H.third hm
  have s : (↑(vN+16) : ℝ) = 65 := by norm_num [hm]
  simp only [s] at sq
  have e := CleanSpectrum.mixed49 (A.map f) (D.map f) herm even sq off rows
    (by rw [tr]; exact_mod_cast (show A.trace = 188 by omega))
    (by rw [← Matrix.map_mul,tr]; exact_mod_cast (show -120 ≤ (A*D).trace by omega))
    (by rw [← Matrix.map_mul,tr]; exact_mod_cast (show (D*D).trace ≤ 318 by omega))
  rw [← Matrix.map_mul,← Matrix.map_mul,tr,tr] at e
  have h : 714000 ≤ 4000*(A*D).trace + 1982*(D*D).trace := by exact_mod_cast e
  change 1194000 ≤ 8000*(∑ i, G.red i) + 1982*(D*D).trace
  omega

end Triple

/-- At order 41 loss three would put the signature of the bordered
matrix strictly between consecutive even integers. -/
theorem forty_one_three_exclusion (hm : m = 7) (t : G.T p = -3) : False :=
  (Triple.sign_cases (G := G) ⟨.inl hm,t,G.clean_exists (.inl hm)⟩).1 hm

/-- The directed red deficit differs from the red degree sum times
the page limit by six times the red triangle count. -/
theorem red_residue (odd : Odd m) :
    (∑ i, ∑ j, G.A i j * G.E i j) % 6 = ((m-1 : ℤ)*(vN*p + G.T p)) % 6 := by
  let f := fun i j k : V => if i < j ∧ i < k then G.A i j * (G.A i k * G.A k j) else 0
  have rot (g : V → V → V → ℤ) :
      (∑ i, ∑ j, ∑ k, g j k i) = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have part (i j k : V) :
      G.A i j * (G.A i k * G.A k j) = f i j k + f j k i + f k i j := by
    unfold f
    by_cases a : i = j
    · subst j; simp [G.loopless]
    by_cases b : j = k
    · subst k; simp [G.loopless]
    by_cases c : i = k
    · subst k; simp [G.loopless]
    rw [G.symm j k,G.symm j i,G.symm k i]
    split_ifs <;> first | ring1 | omega
  have tri : (∑ i, ∑ j, G.A i j * G.A2 i j) = 3*(∑ i, ∑ j, ∑ k, f i j k) := by
    conv_lhs => simp only [A2,mul_sum,part,sum_add_distrib]
    rw [rot f,rot (fun i j k => f j k i),rot f]; ring
  have edge (i j) : G.A i j * G.E i j = (m-1 : ℤ)*G.A i j - G.A i j*G.A2 i j := by
    by_cases a : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with u|u <;> simp [E,u,a]
  have degs : (∑ i, ∑ j, G.A i j) = vN*p + G.T p := by
    simp only [T,x,deg,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring
  have eq : (∑ i, G.red i) = (m-1 : ℤ)*(vN*p + G.T p) - 3*(∑ i, ∑ j, ∑ k, f i j k) := by
    unfold red seen act
    simp only [edge,sum_sub_distrib,← mul_sum,tri,degs]
  have a : (∑ i, G.red i) = 2*(∑ i, G.red i / 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by have := G.color odd i; omega
  have b : (m-1 : ℤ)*(vN*p + G.T p) = 2*(((m-1 : ℤ)/2)*(vN*p + G.T p)) := by
    obtain ⟨r,h⟩ := odd
    rw [← mul_assoc,show 2*((m-1 : ℤ)/2) = (m-1 : ℤ) by omega]
  change (∑ i, G.red i) % 6 = _
  omega

/-- At order 49 loss three forces a large directed red deficit. -/
theorem forty_nine_three_red (hm : m = 9) (t : G.T p = -3) :
    let R := ∑ i, ∑ j, G.A i j * G.E i j
    let K := G.borderedDeficit
    76 ≤ R ∧ R ≤ 136 ∧ R % 6 = 4 ∧ 1194000 ≤ 8000*R + 1982*(K*K).trace := by
  have H : Triple G := ⟨.inr (.inl hm),t,G.clean_exists (.inr hm)⟩
  have e := H.sign_cases.2 hm
  have r : (∑ i, G.red i) % 6 = 4 := by
    have z := G.red_residue H.odd
    rw [t] at z
    have v : ((m-1 : ℤ)*(vN*p + -3)) % 6 = 4 := by norm_num [hm]
    exact z.trans v
  have n := H.normK
  have u : ∑ i, G.red i ≤ ∑ i, G.w i := sum_le_sum fun i _ => (G.row_bound i i).2
  have w := H.totals
  exact ⟨show 76 ≤ ∑ i, G.red i by omega,show (∑ i, G.red i) ≤ 136 by omega,r,e⟩

/-- Necessary alternatives for a graph at order 41. -/
theorem forty_one_remaining (F : BookGraph 41 7 13) :
    let h := -F.T 19
    (h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 11) ∧
    (h = 5 → ∀ i, F.x 19 i = -1 ∨ F.x 19 i = 0) := by
  have a := clean_loss_bounds (m := 7) F (.inl rfl)
  have lo : 3 ≤ -F.T 19 ∧ (-F.T 19)%2 = 1 := ⟨a.1,a.2.1⟩
  have hi : -F.T 19 ≤ 11 := ((odd_loss_bound (m := 7) F (.inl rfl)).resolve_right
    (by omega)).2
  have ne : F.T 19 ≠ -3 := forty_one_three_exclusion (m := 7) F rfl
  dsimp only
  exact ⟨by omega, fun e => five_two_degrees (m := 7) F (.inl rfl)
    (show F.T 19 = -5 by omega)⟩

/-- Necessary alternatives for a graph at order 49. -/
theorem forty_nine_remaining (F : BookGraph 49 9 15) :
    let h := -F.T 23
    (h = 3 ∨ h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 11 ∨ h = 13) ∧
    (h = 5 → ∀ i, F.x 23 i = -1 ∨ F.x 23 i = 0) ∧
    (h = 3 → ∀ i, F.x 23 i = -1 →
      (F.S 23 i = -1 ∧ F.w i = 4) ∨ (F.S 23 i = -2 ∧ F.w i = 6)) := by
  have a := clean_loss_bounds (m := 9) F (.inr rfl)
  have lo : 3 ≤ -F.T 23 ∧ (-F.T 23)%2 = 1 := ⟨a.1,a.2.1⟩
  have hi : -F.T 23 ≤ 13 := ((odd_loss_bound (m := 9) F (.inr rfl)).resolve_left
    (by omega)).2
  dsimp only
  exact ⟨by omega, fun e => five_two_degrees (m := 9) F (.inr rfl)
    (show F.T 23 = -5 by omega), fun e => three_no_isolated (m := 9) F (.inr rfl)
    (show F.T 23 = -3 by omega)⟩

#print axioms three_low_edge
#print axioms gap6_kernel_trace
#print axioms clean_loss_bounds
#print axioms five_two_degrees
#print axioms clean_thin_bound
#print axioms clean_energy_window
#print axioms odd_loss_bound
#print axioms three_no_isolated
#print axioms forty_one_three_exclusion
#print axioms red_residue
#print axioms forty_nine_three_red
#print axioms forty_one_remaining
#print axioms forty_nine_remaining

end UniversalCompass.BookGraph
