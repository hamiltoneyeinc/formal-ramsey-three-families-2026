import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open Finset

structure CliqueGraph (N s t : ℕ) where
  red : Fin N → Fin N → Bool
  loopless : ∀ x, red x x = false
  symm : ∀ x y, red x y = red y x
  noRed : ∀ S : Finset (Fin N), S.card = s →
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → red x y = true)
  noBlue : ∀ T : Finset (Fin N), T.card = t →
    ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red x y = false)

structure Color3Graph (N k0 k1 k2 : ℕ) where
  col : Fin N → Fin N → Fin 3
  symm : ∀ x y, col x y = col y x
  noMono : ∀ i : Fin 3, ∀ S : Finset (Fin N),
    S.card = (if i = 0 then k0 else if i = 1 then k1 else k2) →
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = i)

def PentagonGood {n k : ℕ} (G : CliqueGraph n 3 k) : Prop :=
  ¬ ∃ a b c d e : Fin n, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    G.red a c = true ∧ G.red c e = true ∧ G.red e b = true ∧
    G.red b d = true ∧ G.red d a = true

namespace Copies

variable {n s k l : ℕ}

private theorem triangle (G : CliqueGraph n 3 k) (x y z : Fin n)
    (a : G.red x y = true) (b : G.red x z = true) (c : G.red y z = true) : False := by
  have ne : ∀ u v, G.red u v = true → u ≠ v := by
    rintro u _ h rfl
    simp [G.loopless] at h
  have hxy := ne x y a
  have hxz := ne x z b
  have hyz := ne y z c
  apply G.noRed {x,y,z} (by simp [hxy,hxz,hyz])
  have a' := (G.symm y x).trans a
  have b' := (G.symm z x).trans b
  have c' := (G.symm z y).trans c
  simp [a,b,c,a',b',c']

private theorem pull {α β : Type} [DecidableEq β] (f : α ↪ β)
    (R : β → β → Prop) {m : ℕ}
    (h : ∀ T : Finset β, T.card = m → ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → R x y))
    (S : Finset α) (hs : S.card = m)
    (a : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R (f x) (f y)) : False := by
  apply h (S.image f) ((card_image_of_injective _ f.injective).trans hs)
  intro x hx y hy d
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact a u hu v hv (fun e => d (congrArg f e))

abbrev V (l n : ℕ) := Fin l × Fin n

structure Pattern (l : ℕ) where
  tie : Fin l → Fin l → Bool
  arc : Fin l → Fin l → Bool
  symm : ∀ i j, tie i j = tie j i
  diag : ∀ i, tie i i = false
  free : ∀ i j k, (tie i j → tie j k → tie i k → False) ∧
    (tie i j → arc j k → arc i k → False) ∧
    (arc i j → tie j k → arc i k → False) ∧
    (arc i j → arc j k → arc i k → False)

def five : Pattern 5 where
  tie i j := (i + 2 == j) || (j + 2 == i)
  arc i j := i + 1 == j
  symm := by decide
  diag := by decide
  free := by decide

def block (i : Fin 6) : Fin 2 := ⟨i.val / 3, by omega⟩
def pos (i : Fin 6) : Fin 3 := ⟨i.val % 3, by omega⟩

def six : Pattern 6 where
  tie i j := block i != block j
  arc i j := block i == block j && pos i + 1 == pos j
  symm := by decide
  diag := by decide
  free := by decide

def edge (P : Pattern l) (x y : V l n) : Bool :=
  if x.2 < y.2 then P.arc x.1 y.1 else
  if y.2 < x.2 then P.arc y.1 x.1 else P.tie x.1 y.1

theorem flip (P : Pattern l) (x y : V l n) : edge P x y = edge P y x := by
  unfold edge
  rcases lt_trichotomy x.2 y.2 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,P.symm x.1 y.1]
  · simp [h,not_lt.mpr h.le]

private theorem noTriangle (P : Pattern l) (x y z : V l n)
    (a : edge P x y) (b : edge P x z) (c : edge P y z) : False := by
  have sorted (u v w : V l n) (h : u.2 ≤ v.2) (g : v.2 ≤ w.2)
      (r : edge P u v) (t : edge P u w) (q : edge P v w) : False := by
    obtain ⟨s₀,s₁,s₂,s₃⟩ := P.free u.1 v.1 w.1
    simp only [edge, not_lt.mpr h, not_lt.mpr g, not_lt.mpr (h.trans g),
      if_false] at r t q
    rcases h.eq_or_lt with h|h <;> rcases g.eq_or_lt with g|g
    · simp only [h,g,lt_self_iff_false,if_false] at r t q
      exact s₀ r q t
    · rw [if_neg (not_lt.mpr h.ge)] at r
      rw [if_pos g] at q
      rw [if_pos (h.trans_lt g)] at t
      exact s₁ r q t
    · rw [if_pos h] at r
      rw [if_neg (not_lt.mpr g.ge)] at q
      rw [if_pos (h.trans_eq g)] at t
      exact s₂ r q t
    · rw [if_pos h] at r
      rw [if_pos g] at q
      rw [if_pos (h.trans g)] at t
      exact s₃ r q t
  have a' := (flip P y x).trans a
  have b' := (flip P z x).trans b
  have c' := (flip P z y).trans c
  rcases le_total x.2 y.2 with h|h
  · rcases le_total y.2 z.2 with g|g
    · exact sorted x y z h g a b c
    rcases le_total x.2 z.2 with f|f
    · exact sorted x z y f g b a c'
    exact sorted z x y f h b' c' a
  rcases le_total x.2 z.2 with g|g
  · exact sorted y x z h g a' c b
  rcases le_total y.2 z.2 with f|f
  · exact sorted y z x f g c a' b'
  exact sorted z y x f h c' b' a'

/-- Equal labels would give two vertices with identical old neighborhoods.
Among the other three vertices at most one could miss that neighborhood. -/
private theorem distinct (P : Pattern l) (G : CliqueGraph n 3 k)
    (S : Finset (V l n)) (hs : S.card = 5)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.red x.2 y.2 || edge P x y) :
    Set.InjOn Prod.snd (S : Set (V l n)) := by
  intro u hu v hv e
  change u.2 = v.2 at e
  by_contra d
  have uv := h u hu v hv d
  simp only [e,G.loopless,Bool.false_or] at uv
  let T := (S.erase u).erase v
  have ht : T.card = 3 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm d,hv⟩),
      card_erase_of_mem hu,hs]
  have old (x : V l n) (hx : x ∈ T) : G.red u.2 x.2 = true := by
    obtain ⟨xv,hx⟩ := mem_erase.mp hx
    obtain ⟨xu,hx⟩ := mem_erase.mp hx
    have a := h u hu x hx xu.symm
    have b := h v hv x hx xv.symm
    by_contra! p
    rw [← e] at b
    simp [p] at a b
    exact noTriangle P u v x uv a b
  have fresh (x : V l n) (hx : x ∈ T) (y : V l n) (hy : y ∈ T)
      (xy : x ≠ y) : edge P x y := by
    have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    rcases Bool.or_eq_true_iff.mp (h x (sub hx) y (sub hy) xy) with r|r
    · exact (triangle G _ _ _ (old x hx) (old y hy) r).elim
    exact r
  obtain ⟨x,y,z,xy,xz,yz,he⟩ := card_eq_three.mp ht
  have hx : x ∈ T := by simp [he]
  have hy : y ∈ T := by simp [he]
  have hz : z ∈ T := by simp [he]
  exact noTriangle P x y z (fresh x hx y hy xy) (fresh x hx z hz xz) (fresh y hy z hz yz)

private def hit (P : Pattern l) (i j k : Fin l) : Bool :=
  P.arc i j || P.arc i k || P.arc j k

private def firstFour (P : Pattern l) (a b c d : Fin l) : Bool :=
  hit P a b c && hit P a b d && hit P a c d && hit P b c d

private def lastVertex (P : Pattern l) (a b c d e : Fin l) : Bool :=
  hit P a b e && hit P a c e && hit P a d e && hit P b c e && hit P b d e && hit P c d e

private theorem coverFive : ∀ a b c d, firstFour five a b c d →
    ∀ e, lastVertex five a b c d e → False := by
  decide +kernel

private theorem coverSix : ∀ a b c d, firstFour six a b c d →
    ∀ e, lastVertex six a b c d e →
    (six.arc a c || six.arc c e || six.arc b e || six.arc b d || six.arc a d) = false := by
  decide +kernel

private theorem noFive (P : Pattern l) (G : CliqueGraph n 3 k)
    (forbid : ∀ a b c d, firstFour P a b c d → ∀ e, lastVertex P a b c d e →
      (P.arc a c || P.arc c e || P.arc b e || P.arc b d || P.arc a d) = false ∧ PentagonGood G)
    (S : Finset (V l n)) (hs : S.card = 5)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.red x.2 y.2 || edge P x y) : False := by
  let B := S.image Prod.snd
  have hb : B.card = 5 := (card_image_iff.mpr (distinct P G S hs h)).trans hs
  let f := B.orderEmbOfFin hb
  have lift (i : Fin 5) : ∃ a : Fin l, (a, f i) ∈ S := by
    obtain ⟨⟨a,x⟩,ha,r⟩ := mem_image.mp (B.orderEmbOfFin_mem hb i)
    exact ⟨a,by rw [← show x = f i from r]; exact ha⟩
  choose g hg using lift
  have pair (i j : Fin 5) (lt : i < j) : G.red (f i) (f j) || P.arc (g i) (g j) := by
    have m := f.strictMono lt
    have p := h _ (hg i) _ (hg j) (fun q => m.ne (congrArg Prod.snd q))
    simpa [edge,m,not_lt.mpr m.le] using p
  have triple (i j t : Fin 5) (ij : i < j) (jt : j < t) : hit P (g i) (g j) (g t) := by
    by_contra! bad
    simp [hit] at bad
    obtain ⟨⟨p,q⟩,r⟩ := bad
    exact triangle G _ _ _ (by simpa [p] using pair i j ij)
      (by simpa [q] using pair i t (ij.trans jt)) (by simpa [r] using pair j t jt)
  have hc : firstFour P (g 0) (g 1) (g 2) (g 3) ∧ lastVertex P (g 0) (g 1) (g 2) (g 3) (g 4) := by
    simp only [firstFour,lastVertex,Bool.and_eq_true]
    repeat' first | constructor | exact triple _ _ _ (by decide) (by decide)
  obtain ⟨p,q⟩ := forbid _ _ _ _ hc.1 _ hc.2
  simp only [Bool.or_eq_false_iff] at p
  obtain ⟨⟨⟨⟨ac,ce⟩,be⟩,bd⟩,ad⟩ := p
  apply q
  refine ⟨f 0,f 1,f 2,f 3,f 4,f.strictMono (by decide),f.strictMono (by decide),
    f.strictMono (by decide),f.strictMono (by decide),?_,?_,?_,?_,?_⟩
  · simpa [ac] using pair 0 2 (by decide)
  · simpa [ce] using pair 2 4 (by decide)
  · rw [G.symm]; simpa [be] using pair 1 4 (by decide)
  · simpa [bd] using pair 1 3 (by decide)
  · rw [G.symm]; simpa [ad] using pair 0 3 (by decide)

def layers (T : Finset (V l n)) (x : Fin n) : Finset (Fin l) :=
  univ.filter (fun i => (i,x) ∈ T)

@[simp] theorem mem_layers {T : Finset (V l n)} {x : Fin n} {i : Fin l} :
    i ∈ layers T x ↔ (i,x) ∈ T := by simp [layers]

private theorem count (T : Finset (V l n)) :
    T.card = ∑ x ∈ T.image Prod.snd, (layers T x).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := T.image Prod.snd)
    (s := T) (fun _ hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun x _ => ?_
  apply card_bij (fun p _ => p.1)
  · rintro ⟨i,y⟩ h
    exact mem_layers.mpr (by rw [← (mem_filter.mp h).2]; exact (mem_filter.mp h).1)
  · intro p hp q hq e
    exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · exact fun i hi => ⟨(i,x),mem_filter.mpr ⟨mem_layers.mp hi,rfl⟩,rfl⟩

private structure Avoids (P : Pattern l) (T : Finset (V l n)) : Prop where
  same : ∀ x, ∀ i ∈ layers T x, ∀ j ∈ layers T x, P.tie i j = false
  diff : ∀ x y, x < y → ∀ i ∈ layers T x, ∀ j ∈ layers T y, P.arc i j = false

private theorem blue (P : Pattern l) (G : CliqueGraph n s k)
    (bound : ∀ T : Finset (V l n), (T.image Prod.snd).card < k → Avoids P T → T.card < k + 3)
    (T : Finset (V l n)) (ht : T.card = k + 3)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (G.red x.2 y.2 || edge P x y) = false) : False := by
  have proj : (T.image Prod.snd).card < k := by
    by_contra! hle
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq hle
    apply G.noBlue B hc
    intro x hx y hy d
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hb hx)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hb hy)
    exact (Bool.or_eq_false_iff.mp (h u hu v hv (fun e => d (congrArg Prod.snd e)))).1
  apply (ne_of_lt (bound T proj ?_)) ht
  constructor
  · intro x i hi j hj
    by_cases d : i = j
    · exact d ▸ P.diag i
    have a := (Bool.or_eq_false_iff.mp (h _ (mem_layers.mp hi) _ (mem_layers.mp hj)
      (fun e => d (congrArg Prod.fst e)))).2
    simpa [edge] using a
  · intro x y lt i hi j hj
    have a := (Bool.or_eq_false_iff.mp (h _ (mem_layers.mp hi) _ (mem_layers.mp hj)
      (fun e => lt.ne (congrArg Prod.snd e)))).2
    simpa [edge,lt] using a

private theorem fiveBound (T : Finset (V 5 n)) (small : (T.image Prod.snd).card < k)
    (h : Avoids five T) : T.card < k + 3 := by
  let B := T.image Prod.snd
  let D := B.filter (fun x => 1 < (layers T x).card)
  have pair (x : Fin n) (hx : 1 < (layers T x).card) :
      ∃ i, i ∈ layers T x ∧ i + 1 ∈ layers T x := by
    obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp hx
    have adj : ∀ a b, a ≠ b → five.tie a b = false → a + 1 = b ∨ b + 1 = a := by decide
    rcases adj i j d (h.same x i hi j hj) with e|e
    · exact ⟨i,hi,e.symm ▸ hj⟩
    · exact ⟨j,hj,e.symm ▸ hi⟩
  have size (x : Fin n) : (layers T x).card ≤ 2 := by
    by_cases hx : 1 < (layers T x).card
    · obtain ⟨i,hi,hj⟩ := pair x hx
      refine le_trans (card_le_card (t := {i,i+1}) ?_) card_le_two
      intro j hj'
      have only : ∀ a b, five.tie a b = false → five.tie (a+1) b = false →
          b = a ∨ b = a+1 := by decide
      simpa using only i j (h.same x _ hi _ hj') (h.same x _ hj _ hj')
    omega
  have limit : D.card ≤ 3 := by
    by_contra! large
    obtain ⟨A,sub,ha⟩ := exists_subset_card_eq (show 4 ≤ D.card from large)
    let f := A.orderEmbOfFin ha
    have pairs (i : Fin 4) := pair (f i) (mem_filter.mp (sub (A.orderEmbOfFin_mem ha i))).2
    choose g hg using pairs
    let ok := fun i j => !five.arc i j && !five.arc (i+1) j && !five.arc i (j+1)
    have step (i j : Fin 4) (lt : i < j) : ok (g i) (g j) := by
      have a := h.diff _ _ (f.strictMono lt)
      simp [ok,a _ (hg i).1 _ (hg j).1,a _ (hg i).2 _ (hg j).1,a _ (hg i).1 _ (hg j).2]
    have impossible : ∀ a b c d, ok a b → ok a c → ok a d → ok b c → ok b d → ok c d → False := by
      unfold ok
      decide
    exact impossible _ _ _ _ (step 0 1 (by decide)) (step 0 2 (by decide)) (step 0 3 (by decide))
      (step 1 2 (by decide)) (step 1 3 (by decide)) (step 2 3 (by decide))
  have total : T.card ≤ B.card + D.card := by
    rw [count]
    calc
      _ ≤ ∑ x ∈ B, (1 + if 1 < (layers T x).card then 1 else 0 : ℕ) := by
        refine sum_le_sum fun x _ => ?_
        have := size x
        split <;> omega
      _ = _ := by simp [D,sum_add_distrib,sum_boole]
  unfold B at total
  omega

private theorem sixBound (hk : 4 ≤ k) (T : Finset (V 6 n))
    (small : (T.image Prod.snd).card < k) (h : Avoids six T) : T.card < k + 3 := by
  let B := T.image Prod.snd
  let f := fun x => (layers T x).card
  have blocks (x : Fin n) : ∃ b, ∀ i ∈ layers T x, block i = b := by
    by_cases hx : (layers T x).Nonempty
    · obtain ⟨j,hj⟩ := hx
      exact ⟨block j, fun i hi => by simpa [six] using h.same x i hi j hj⟩
    exact ⟨0,fun i hi => (hx ⟨i,hi⟩).elim⟩
  choose b hb using blocks
  have inj (x : Fin n) : Set.InjOn pos (layers T x : Set (Fin 6)) := by
    intro i hi j hj eq
    have unique : ∀ i j, block i = block j → pos i = pos j → i = j := by decide
    exact unique i j ((hb x i hi).trans (hb x j hj).symm) eq
  have cap (A : Finset (Fin 3)) : A.card ≤ 3 := by
    simpa using card_le_univ A
  have size (x) : f x ≤ 3 := by
    have p := cap ((layers T x).image pos)
    rwa [card_image_iff.mpr (inj x)] at p
  have across (x y) (lt : x < y) (e : b x = b y) : f x + f y ≤ 3 := by
    let shift : Fin 3 → Fin 3 := fun i => i + 1
    have mono : Function.Injective shift := by
      intro i j
      exact (show ∀ i j : Fin 3, i + 1 = j + 1 → i = j by decide) i j
    have dis : Disjoint (((layers T x).image pos).image shift) ((layers T y).image pos) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      obtain ⟨j,hj,r⟩ := mem_image.mp hz'
      have q := h.diff x y lt i hi j hj
      simp [six,hb x i hi,hb y j hj,e,r,shift] at q
    have p := cap ((((layers T x).image pos).image shift) ∪ ((layers T y).image pos))
    rwa [card_union_of_disjoint dis,card_image_of_injective _ mono,
      card_image_iff.mpr (inj x),card_image_iff.mpr (inj y)] at p
  have same (x y) (d : x ≠ y) (e : b x = b y) : f x + f y ≤ 3 := by
    rcases lt_or_gt_of_ne d with lt|lt
    · exact across x y lt e
    rw [add_comm]
    exact across y x lt e.symm
  let D := B.filter (fun x => 1 < f x)
  let E := B.filter (fun x => 2 < f x)
  have lim : D.card ≤ 2 := by
    have u : Set.InjOn b (D : Set (Fin n)) := by
      intro x hx y hy e
      have p := (mem_filter.mp hx).2
      have q := (mem_filter.mp hy).2
      by_contra d
      have := same x y d e
      omega
    simpa [card_image_iff.mpr u] using card_le_univ (D.image b)
  have total : T.card ≤ B.card + D.card + E.card := by
    rw [count]
    calc
      _ ≤ ∑ x ∈ B, (1 + (if 1 < f x then 1 else 0) + (if 2 < f x then 1 else 0) : ℕ) := by
        refine sum_le_sum fun x _ => ?_
        change f x ≤ _
        have := size x
        split_ifs <;> omega
      _ = _ := by simp [D,E,sum_add_distrib,sum_boole]
  change B.card < k at small
  by_cases he : 1 < E.card
  · obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp he
    have p := (mem_filter.mp hx).2
    have q := (mem_filter.mp hy).2
    have ne : b x ≠ b y := fun w => by have := same x y d w; omega
    have sub : B ⊆ {x,y} := by
      intro z hz
      obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hz
      have t : 0 < f j := card_pos.mpr ⟨i,mem_layers.mpr hi⟩
      change j ∈ ({x,y} : Finset _)
      simp only [mem_insert,mem_singleton]
      by_contra! r
      rcases show b j = b x ∨ b j = b y by omega with w|w
      · have := same j x r.1 w
        omega
      have := same j y r.2 w
      omega
    have ub := (card_le_card sub).trans card_le_two
    have ue : E.card ≤ B.card := card_le_card (filter_subset _ _)
    omega
  omega

private def merged (P : Pattern l) (G : CliqueGraph n 3 k)
    (bound : ∀ T : Finset (V l n), (T.image Prod.snd).card < k → Avoids P T → T.card < k + 3)
    (forbid : ∀ a b c d, firstFour P a b c d → ∀ e, lastVertex P a b c d e →
      (P.arc a c || P.arc c e || P.arc b e || P.arc b d || P.arc a d) = false ∧ PentagonGood G) :
    CliqueGraph (l * n) 5 (k+3) :=
  let f : Fin (l*n) ↪ V l n := finProdFinEquiv.symm.toEmbedding
  { red := fun x y => G.red (f x).2 (f y).2 || edge P (f x) (f y)
    loopless := fun x => by simp [edge,P.diag,G.loopless]
    symm := fun x y => by rw [G.symm,flip]
    noRed := pull f (fun x y => (G.red x.2 y.2 || edge P x y) = true) (noFive P G forbid)
    noBlue := pull f (fun x y => (G.red x.2 y.2 || edge P x y) = false) (blue P G bound) }

private def paint (G : CliqueGraph n s k) (x y : V 6 n) : Fin 3 :=
  if G.red x.2 y.2 then 1 else if edge six x y then 0 else 2

private theorem colorBound (G : CliqueGraph n s k) (hk : 4 ≤ k) (i : Fin 3)
    (T : Finset (V 6 n)) (ht : T.card = (if i = 0 then 3 else if i = 1 then s else k+3))
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → paint G x y = i) : False := by
  fin_cases i
  · have aux (x) (hx : x ∈ T) (y) (hy : y ∈ T) (d : x ≠ y) : edge six x y := by
      have t := h x hx y hy d
      unfold paint at t
      split_ifs at t <;> first | assumption | contradiction
    obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (show T.card = 3 from ht)
    have ha : a ∈ T := by simp [e]
    have hb : b ∈ T := by simp [e]
    have hc : c ∈ T := by simp [e]
    exact noTriangle six a b c (aux _ ha _ hb ab) (aux _ ha _ hc ac) (aux _ hb _ hc bc)
  · have old (x) (hx : x ∈ T) (y) (hy : y ∈ T) (d : x ≠ y) : G.red x.2 y.2 := by
      have t := h x hx y hy d
      unfold paint at t
      split_ifs at t <;> first | assumption | contradiction
    have inj : Set.InjOn Prod.snd (T : Set (V 6 n)) := by
      intro x hx y hy eq
      by_contra d
      have := old x hx y hy d
      rw [show x.2 = y.2 from eq,G.loopless] at this
      contradiction
    apply G.noRed (T.image Prod.snd) ((card_image_iff.mpr inj).trans ht)
    intro x hx y hy d
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact old a ha b hb (fun e => d (congrArg Prod.snd e))
  · apply blue six G (sixBound hk) T ht
    intro x hx y hy d
    have t := h x hx y hy d
    unfold paint at t
    split_ifs at t <;> first | contradiction | simp_all

end Copies

open Copies

theorem r_5_k_add_3_five_copy (k n : ℕ) (_hk : 3 ≤ k) (h : Nonempty (CliqueGraph n 3 k)) :
    Nonempty (CliqueGraph (5 * n) 5 (k + 3)) := by
  obtain ⟨G⟩ := h
  exact ⟨merged five G fiveBound fun a b c d p e q => (coverFive a b c d p e q).elim⟩

theorem r_3_s_m_add_3_six_copy (s m n : ℕ) (hm : 4 ≤ m) (h : Nonempty (CliqueGraph n s m)) :
    Nonempty (Color3Graph (6 * n) 3 s (m + 3)) := by
  obtain ⟨G⟩ := h
  let f : Fin (6*n) ↪ V 6 n := finProdFinEquiv.symm.toEmbedding
  exact ⟨{ col := fun x y => paint G (f x) (f y)
           symm := fun x y => by unfold paint; rw [G.symm,Copies.flip]
           noMono := fun i => pull f (fun x y => paint G x y = i) (colorBound G hm i) }⟩

theorem r_5_k_add_3_six_copy_pentagon (k n : ℕ) (hk : 4 ≤ k)
    (G : CliqueGraph n 3 k) (good : PentagonGood G) :
    Nonempty (CliqueGraph (6 * n) 5 (k + 3)) :=
  ⟨merged six G (sixBound hk) fun a b c d p e q => ⟨coverSix a b c d p e q,good⟩⟩

namespace Circulant

private def differences : List ℕ := [1,3,5,12,19,26,33,40,42,44]

private def gap (x y : Fin 45) : ℕ := (y.val + 45 - x.val) % 45

private def red (x y : Fin 45) : Bool := differences.contains (gap x y)

private theorem diag (x : Fin 45) : red x x = false := by
  have t : gap x x = 0 := by unfold gap; omega
  unfold red
  rw [t]
  decide

private theorem symmetry (x y : Fin 45) : red x y = red y x := by
  have closed : ∀ a : Fin 45,
      differences.contains a.val = differences.contains ((45 - a.val) % 45) := by decide
  have e : gap y x = (45 - gap x y) % 45 := by unfold gap; omega
  unfold red
  rw [e]
  exact closed ⟨gap x y,Nat.mod_lt _ (by decide)⟩

private theorem translate (a x y : Fin 45) :
    gap x y = (gap a y + 45 - gap a x) % 45 := by
  unfold gap
  omega

private theorem noTriangle (S : Finset (Fin 45)) (hs : S.card = 3)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → red x y) : False := by
  have sep : ∀ i ∈ differences, ∀ j ∈ differences, (j+45-i)%45 ∉ differences := by decide
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp hs
  have a := List.contains_iff_mem.mp (show differences.contains (gap x y) from
    h x (by simp) y (by simp) xy)
  have b := List.contains_iff_mem.mp (show differences.contains (gap x z) from
    h x (by simp) z (by simp) xz)
  have c := List.contains_iff_mem.mp (show differences.contains (gap y z) from
    h y (by simp) z (by simp) yz)
  rw [translate x y z] at c
  exact sep _ a _ b c

/-- At step i the next offset is at most 4i. A branch closes as soon as
the offsets fail to increase or a forbidden difference occurs. -/
private def blocked : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | r+1, i, xs => (List.range (4*i+1)).all fun x =>
      xs.any (fun y => x ≤ y || differences.contains (x-y)) || blocked r (i+1) (x::xs)

private theorem closedTree : blocked 9 1 [0] = true := by
  decide +kernel

private theorem follow (f : ℕ → ℕ) (bound : ∀ i < 11, f i ≤ 4*i)
    (ok : ∀ i j, i < j → j < 11 → f i < f j ∧ f j - f i ∉ differences)
    (r i : ℕ) (xs : List ℕ) (len : i+r ≤ 11)
    (prior : ∀ x ∈ xs, ∃ j < i, f j = x) : blocked r i xs = false := by
  induction r generalizing i xs with
  | zero => rfl
  | succ r ih =>
    by_contra! h
    change ¬ blocked (r+1) i xs = false at h
    rw [Bool.not_eq_false,blocked,List.all_eq_true] at h
    have q := h (f i) (List.mem_range.mpr (Nat.lt_succ_of_le (bound i (by omega))))
    have next : blocked r (i+1) (f i::xs) = false := by
      apply ih _ _ (by omega)
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨i,by omega,rfl⟩
      obtain ⟨j,hj,e⟩ := prior x hx
      exact ⟨j,by omega,e⟩
    rw [next,Bool.or_false,List.any_eq_true] at q
    obtain ⟨x,hx,p⟩ := q
    obtain ⟨j,hj,rfl⟩ := prior x hx
    obtain ⟨a,b⟩ := ok j i hj (by omega)
    simp [not_le.mpr a,b] at p

/-- Start at a vertex maximizing the excess over the mean spacing of 45/11.
Every subsequent offset is at most 45i/11, hence at most 4i for i < 11. -/
private theorem independence (T : Finset (Fin 45)) (ht : T.card = 11)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → red x y = false) : False := by
  let F := T.orderEmbOfFin ht
  let score := fun i : Fin 11 => 11 * (F i).val + 45 * (11 - i.val)
  obtain ⟨p,_,best⟩ := exists_max_image univ score univ_nonempty
  let idx := fun i : ℕ => (⟨(p.val+i)%11,by omega⟩ : Fin 11)
  let x := fun i => F (idx i)
  let f := fun i => gap (F p) (x i)
  let turn := fun i : ℕ => (p.val+i)/11
  have index (i) : (idx i).val + 11*turn i = p.val+i := by
    exact Nat.mod_add_div _ _
  have rep (i) (hi : i < 11) : f i + (F p).val = (x i).val + 45*turn i := by
    have a := index i
    change ((F (idx i)).val + 45 - (F p).val)%45 + (F p).val =
      (F (idx i)).val + 45*turn i
    rcases le_or_gt p (idx i) with le|lt
    · have := F.monotone le
      omega
    have := F.strictMono lt
    omega
  have bound (i) (hi : i < 11) : f i ≤ 4*i := by
    have a := best (idx i) (mem_univ _)
    change 11 * (x i).val + 45 * (11 - (idx i).val) ≤
      11 * (F p).val + 45 * (11 - p.val) at a
    have b := index i
    have c := rep i hi
    omega
  have ok (i j) (ij : i < j) (hj : j < 11) : f i < f j ∧ f j - f i ∉ differences := by
    have lt : f i < f j := by
      have a := index i
      have b := index j
      have c := rep i (by omega)
      have d := rep j hj
      by_cases e : turn i = turn j
      · have : x i < x j := F.strictMono (show idx i < idx j by omega)
        omega
      omega
    have ne : x i ≠ x j := fun e => lt.ne (congrArg (gap (F p)) e)
    have blue := h (x i) (T.orderEmbOfFin_mem ht _) (x j) (T.orderEmbOfFin_mem ht _) ne
    have g : gap (x i) (x j) = f j - f i := by
      rw [translate (F p)]
      change (f j + 45 - f i) % 45 = _
      have := bound j hj
      omega
    refine ⟨lt,fun bad => ?_⟩
    unfold red at blue
    rw [g,List.contains_iff_mem.mpr bad] at blue
    contradiction
  have q := follow f bound ok 9 1 [0] (by decide) (by
    simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨0,by decide,Nat.eq_zero_of_le_zero (bound 0 (by decide))⟩)
  rw [closedTree] at q
  contradiction

end Circulant

def G45 : CliqueGraph 45 3 11 where
  red := Circulant.red
  loopless := Circulant.diag
  symm := Circulant.symmetry
  noRed := Circulant.noTriangle
  noBlue := Circulant.independence

namespace Circulant

/-- In star order consecutive positive differences sum to less than one turn,
whereas all five together must sum to two turns. -/
private theorem star : ∀ a ∈ differences, ∀ b ∈ differences, a+b < 45 →
    ∀ c ∈ differences, b+c < 45 → 45 < a+b+c →
    ∀ d ∈ differences, c+d < 45 → 45 < b+c+d → 90 - (a+b+c+d) ∉ differences := by
  decide +kernel

theorem pentagon : PentagonGood G45 := by
  rintro ⟨a,b,c,d,e,ab,bc,cd,de,ac,ce,eb,bd,da⟩
  have mem (x y) (r : G45.red x y) : gap x y ∈ differences :=
    List.contains_iff_mem.mp r
  have ha := mem _ _ ac
  have hb := mem _ _ ce
  have hc := mem _ _ eb
  have hd := mem _ _ bd
  have he := mem _ _ da
  have up (x y : Fin 45) (lt : x < y) : gap x y = y.val - x.val := by
    unfold gap
    omega
  have down (x y : Fin 45) (lt : y < x) : gap x y = y.val + 45 - x.val := by
    unfold gap
    omega
  rw [up a c (ab.trans bc)] at ha
  rw [up c e (cd.trans de)] at hb
  rw [down e b (bc.trans (cd.trans de))] at hc
  rw [up b d (bc.trans cd)] at hd
  rw [down d a (ab.trans (bc.trans cd))] at he
  apply star _ ha _ hb (by omega) _ hc (by omega) (by omega) _ hd (by omega) (by omega)
  convert he using 1
  omega

end Circulant

theorem r_5_14_ge_271 : Nonempty (CliqueGraph 270 5 14) :=
  r_5_k_add_3_six_copy_pentagon 11 45 (by decide) G45 Circulant.pentagon

section Rainbow

variable {n : ℕ} (col : Fin n → Fin n → Fin 3)

private def ind (i : Fin 3) (x y : Fin n) : ℤ :=
  if x ≠ y ∧ col x y = i then 1 else 0

def d (i : Fin 3) (v : Fin n) : ℤ := ∑ x, ind col i v x

/-- Each edge in the neighborhood is counted in increasing endpoint order. -/
def e (i j : Fin 3) (v : Fin n) : ℤ :=
  ∑ x, ∑ y, if x < y then ind col i x y * ind col j x v * ind col j y v else 0

def S (i : Fin 3) (v : Fin n) : ℤ :=
  d col i v * (n - 2 * d col i v) + 2 * e col i i v -
    2 * ∑ j ∈ univ.erase i, e col i j v

/-- Each rainbow triangle has a unique ordering with edge colors 01, 02, 12
equal to 0, 1, 2 respectively. -/
def rainbowTriangles : ℕ :=
  ∑ x, ∑ y, ∑ z, if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    col x y = 0 ∧ col x z = 1 ∧ col y z = 2 then 1 else 0

private def term (i j k : Fin 3) (x y z : Fin n) : ℤ :=
  ind col i x y * ind col j x z * ind col k y z

private def triangles (i j k : Fin 3) : ℤ :=
  ∑ x, ∑ y, ∑ z, term col i j k x y z

private theorem orderedCount : triangles col 0 1 2 = rainbowTriangles col := by
  simp only [triangles,rainbowTriangles,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [term,ind,mul_ite,mul_one,mul_zero]
  split_ifs <;> grind

variable (sym : ∀ x y, col x y = col y x)
include sym

private theorem symInd (i : Fin 3) (x y : Fin n) : ind col i x y = ind col i y x := by
  unfold ind
  simp only [sym x y,ne_comm (a := x) (b := y)]

private theorem swapLast (i j k : Fin 3) : triangles col i j k = triangles col i k j := by
  unfold triangles
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  unfold term
  rw [symInd col sym i x y]
  ring

private theorem swapFirst (i j k : Fin 3) : triangles col i j k = triangles col j i k := by
  unfold triangles
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  unfold term
  rw [symInd col sym k y z]
  ring

private theorem doubleEdges (i j : Fin 3) :
    2 * ∑ v, e col i j v = triangles col i j j := by
  have localEq (v : Fin n) : 2 * e col i j v = ∑ x, ∑ y, term col i j j x y v := by
    rw [two_mul]
    unfold e
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold term
    rcases lt_trichotomy x y with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst y
      simp [ind]
    rw [if_neg (not_lt.mpr h.le),if_pos h,symInd col sym i y x]
    ring
  rw [mul_sum]
  simp_rw [localEq]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private def wedge (i : Fin 3) (x y z : Fin n) : ℤ :=
  ind col i x y * (1 - ind col i x z - ind col i y z)

private theorem degreeSum (i : Fin 3) :
    ∑ v, d col i v * (n - 2 * d col i v) = ∑ x, ∑ y, ∑ z, wedge col i x y z := by
  have swap : (∑ x, ∑ y, ∑ z, ind col i x y * ind col i y z) =
      ∑ x, ∑ y, ∑ z, ind col i x y * ind col i x z := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [symInd col sym i x y]
  conv_rhs => simp only [wedge,mul_sub,mul_one,sum_sub_distrib]
  rw [swap,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [d,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

omit sym in
private theorem scoreSum (i : Fin 3) :
    ∑ v, S col i v = (∑ v, d col i v * (n - 2 * d col i v)) +
      2 * (2 * ∑ v, e col i i v) -
      ((2 * ∑ v, e col i 0 v) + (2 * ∑ v, e col i 1 v) + (2 * ∑ v, e col i 2 v)) := by
  simp only [S,sum_erase_eq_sub (mem_univ i),Fin.sum_univ_three,mul_sub,mul_add,
    sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

/-- The two remaining terms orient the distinguished edge in opposite ways. -/
private theorem localIdentity (i : Fin 3) (x y z : Fin n) :
    wedge col i x y z + 2 * term col i i i x y z -
      (term col i 0 0 x y z + term col i 1 1 x y z + term col i 2 2 x y z) =
    term col i (i+1) (i+2) x y z + term col i (i+2) (i+1) x y z := by
  by_cases xy : x = y
  · subst y; simp [wedge,term,ind]
  by_cases c : col x y = i
  · by_cases xz : x = z
    · subst z; simp [wedge,term,ind,xy,Ne.symm xy,sym y x,c]
    by_cases yz : y = z
    · subst z; simp [wedge,term,ind,xy,c]
    let t := fun a b : Fin 3 => if a = b then (1 : ℤ) else 0
    have table : ∀ i a b : Fin 3,
        1 - t a i - t b i + 2 * (t a i * t b i) -
          (t a 0 * t b 0 + t a 1 * t b 1 + t a 2 * t b 2) =
        t a (i+1) * t b (i+2) + t a (i+2) * t b (i+1) := by
      unfold t
      decide
    simpa [wedge,term,ind,xy,xz,yz,c,t] using table i (col x z) (col y z)
  simp [wedge,term,ind,c]

private theorem decompose (i : Fin 3) :
    ∑ v, S col i v = triangles col i (i+1) (i+2) + triangles col i (i+2) (i+1) := by
  rw [scoreSum,degreeSum col sym]
  simp only [doubleEdges col sym,triangles,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => localIdentity col sym i x y z

theorem rainbow_triangle_sum (i : Fin 3) :
    ∑ v, S col i v = 2 * (rainbowTriangles col : ℤ) := by
  rw [decompose col sym,swapLast col sym i (i+2),← two_mul,← orderedCount]
  congr 1
  fin_cases i
  · rfl
  · exact (swapLast col sym 1 2 0).trans (swapFirst col sym 1 0 2)
  · exact (swapFirst col sym 2 0 1).trans (swapLast col sym 0 2 1)

theorem rainbow_triangle_identity : ∀ i : Fin 3, ∑ v, S col i v = 2 * (rainbowTriangles col : ℤ) :=
  rainbow_triangle_sum col sym

theorem rainbow_weighted_contradiction (w : Fin 3 → ℤ) (hw : w 0 + w 1 + w 2 = 0)
    (pos : ∀ v, 0 < ∑ i, w i * S col i v) : n = 0 := by
  by_contra hn
  have hp := sum_pos (s := univ) (fun v _ => pos v) ⟨⟨0,Nat.pos_of_ne_zero hn⟩,mem_univ _⟩
  rw [sum_comm] at hp
  simp only [← mul_sum,rainbow_triangle_sum col sym,← sum_mul,Fin.sum_univ_three,hw,
    zero_mul,lt_self_iff_false] at hp

end Rainbow
