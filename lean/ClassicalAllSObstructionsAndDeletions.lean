import UniversalCopyLiftsAllS

open Finset Copies
open private Copies.pull Copies.blue Copies.fiveBound Copies.noTriangle from ClassicalCopyLifts
open private CopyLift.pattern CopyLift.nextPos CopyLift.blueSix CopyLift.Old
  CopyLift.oldOn CopyLift.oldSize CopyLift.insertOld CopyLift.decompose CopyLift.lift
  from UniversalCopyLiftsAllS

variable {l m n s t k a b d : ℕ} {cs ds : List ℕ}

/-- A transversal of all cliques of order m for a given relation. -/
def HitsCliques {α : Type} [DecidableEq α] (H : Finset α) (R : α → α → Prop) (m : ℕ) : Prop :=
  ∀ S : Finset α, S.card = m → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y) → (S ∩ H).Nonempty

section
variable {α : Type} {R : α → α → Prop}

private theorem relax (le : a ≤ b)
    (avoid : ∀ S : Finset α, S.card = a → ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y))
    (S : Finset α) (sz : S.card = b) (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y) : False := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (le.trans_eq sz.symm)
  exact avoid T card fun x hx y hy => cl x (sub hx) y (sub hy)

variable [LinearOrder α] [DecidableEq α] [Fintype α] (H : Finset α) (count : Hᶜ.card = m)

private def keep : Fin m ↪ α :=
  (Hᶜ.orderEmbOfFin count).toEmbedding

private theorem avoidHits (hit : HitsCliques H R a) (S : Finset (Fin m)) (sz : S.card = a)
    (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R (keep H count x) (keep H count y)) : False := by
  let f := keep H count
  obtain ⟨x,hx⟩ := hit (S.map f) ((card_map f).trans sz) (by
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact cl u hu v hv fun e => ne (congrArg f e))
  obtain ⟨inS,inH⟩ := mem_inter.mp hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp inS
  exact mem_compl.mp (Hᶜ.orderEmbOfFin_mem count i) inH

end

private theorem remaining (H : Finset (Fin n)) : Hᶜ.card = n - H.card := by
  rw [card_compl,Fintype.card_fin]

def CliqueGraph.mono (G : CliqueGraph n s k) (hs : s ≤ a) (hk : k ≤ b) :
    CliqueGraph n a b where
  red := G.red
  loopless := G.loopless
  symm := G.symm
  noRed := relax hs G.noRed
  noBlue := relax hk G.noBlue

/-- The red bound may be replaced by any order whose red cliques are all hit. -/
def CliqueGraph.deleteSetOfHits (G : CliqueGraph n s k) (H : Finset (Fin n))
    (hit : HitsCliques H (fun x y => G.red x y = true) a) :
    CliqueGraph (n - H.card) a k :=
  let f := keep H (remaining H)
  { red := fun x y => G.red (f x) (f y)
    loopless := fun x => G.loopless (f x)
    symm := fun x y => G.symm (f x) (f y)
    noRed := avoidHits H (remaining H) hit
    noBlue := Copies.pull f (fun x y => G.red x y = false) G.noBlue }

def CliqueGraph.deleteSet (G : CliqueGraph n s k) (H : Finset (Fin n)) :
    CliqueGraph (n - H.card) s k :=
  G.deleteSetOfHits H fun S sz cl => (G.noRed S sz cl).elim

/-- Simultaneous transversals allow all three bounds to change. -/
def Color3Graph.deleteSetOfHits (G : Color3Graph n a b k) (H : Finset (Fin n))
    (hit : ∀ i : Fin 3, HitsCliques H (fun x y => G.col x y = i)
      (if i = 0 then s else if i = 1 then t else d)) :
    Color3Graph (n - H.card) s t d :=
  let f := keep H (remaining H)
  { col := fun x y => G.col (f x) (f y)
    symm := fun x y => G.symm (f x) (f y)
    noMono := fun i => avoidHits H (remaining H) (hit i) }

def Color3Graph.deleteSet (G : Color3Graph n a b k) (H : Finset (Fin n)) :
    Color3Graph (n - H.card) a b k :=
  G.deleteSetOfHits H fun i S sz cl => (G.noMono i S sz cl).elim

def Color3Graph.deleteSetAt (G : Color3Graph n a b k) (H : Finset (Fin n)) (c : Fin 3)
    (hit : HitsCliques H (fun x y => G.col x y = c) s) :
    Color3Graph (n - H.card) (if c = 0 then s else a) (if c = 1 then s else b)
      (if c = 2 then s else k) := by
  apply G.deleteSetOfHits
  intro i
  by_cases e : i = c
  · subst i
    fin_cases c <;> exact hit
  intro S sz cl
  refine (G.noMono i S ?_ cl).elim
  fin_cases i <;> fin_cases c <;> first | exact sz | exact (e rfl).elim

namespace MultiColorGraph

private def reindex (G : MultiColorGraph n cs k) (f : Fin m ↪ Fin n)
    (len : ds.length = cs.length)
    (avoid : ∀ i : Fin (ds.length + 1), ∀ S : Finset (Fin m), S.card = ds[i.val]?.getD d →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.col (f x) (f y) = some (Fin.cast (congrArg Nat.succ len) i))) :
    MultiColorGraph m ds d where
  col x y := (G.col (f x) (f y)).map (Fin.cast (congrArg Nat.succ len.symm))
  symm x y := by rw [G.symm]
  loopless x y := by simp [G.loopless, f.injective.eq_iff]
  noMono i S sz cl := avoid i S sz fun x hx y hy ne => by
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp (cl x hx y hy ne)
    exact hj

/-- Pointwise relaxation of the ordered list of bounds and of the last color. -/
def mono (G : MultiColorGraph n cs k) (le : List.Forall₂ (· ≤ ·) cs ds) (blue : k ≤ d) :
    MultiColorGraph n ds d := by
  obtain ⟨len,step⟩ := List.forall₂_iff_get.mp le
  refine reindex G (.refl _) len.symm fun i => ?_
  have bound : cs[i.val]?.getD k ≤ ds[i.val]?.getD d := by
    by_cases h : i.val < cs.length
    · have h' := h.trans_eq len
      simpa [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h'] using step i.val h h'
    simp [List.getElem?_eq_none (le_of_not_gt h),
      List.getElem?_eq_none (show ds.length ≤ i.val by omega), blue]
  exact relax bound (G.noMono (Fin.cast (congrArg Nat.succ len.symm) i))

def deleteSetOfHits (G : MultiColorGraph n cs k) (H : Finset (Fin n))
    (len : ds.length = cs.length)
    (hit : ∀ i : Fin (cs.length + 1),
      HitsCliques H (fun x y => G.col x y = some i) (ds[i.val]?.getD d)) :
    MultiColorGraph (n - H.card) ds d :=
  reindex G (keep H (remaining H)) len fun i =>
    avoidHits H (remaining H) (hit (Fin.cast (congrArg Nat.succ len) i))

def deleteSet (G : MultiColorGraph n cs k) (H : Finset (Fin n)) :
    MultiColorGraph (n - H.card) cs k :=
  G.deleteSetOfHits H rfl fun i S sz cl => (G.noMono i S sz cl).elim

/-- An index equal to the list length selects blue. -/
def deleteSetAt (G : MultiColorGraph n cs k) (H : Finset (Fin n))
    (c : Fin (cs.length + 1)) (hit : HitsCliques H (fun x y => G.col x y = some c) s) :
    MultiColorGraph (n - H.card) (cs.set c.val s) (if c.val = cs.length then s else k) := by
  apply G.deleteSetOfHits H List.length_set
  intro i
  rw [List.getElem?_set]
  split
  · next e =>
      obtain rfl := Fin.ext e
      split
      · exact hit
      · have last : c.val = cs.length := by omega
        simpa [last] using hit
  · next ne =>
      intro S sz cl
      refine (G.noMono i S ?_ cl).elim
      by_cases last : c.val = cs.length
      · have h : i.val < cs.length := by omega
        simpa [List.getElem?_eq_getElem h] using sz
      simpa [last] using sz

end MultiColorGraph

/-- The six layers use a directed cycle for small blue bounds. -/
abbrev pattern (k : ℕ) : Pattern 6 := CopyLift.pattern k

/-- All distinct vertices of the set are adjacent through their base labels. -/
abbrev Old (G : CliqueGraph n s k) (A : Finset (V l n)) : Prop := CopyLift.Old G A

private def Bounded (G : CliqueGraph n s k) (S : Finset (V l n)) (b : ℕ) : Prop :=
  ∀ A ⊆ S, Old G A → A.card ≤ b

private theorem baseBound (G : CliqueGraph n s k) (S : Finset (V l n)) :
    Bounded G S (s - 1) :=
  fun _ _ h => Nat.le_sub_one_of_lt (CopyLift.oldSize h)

section
variable {P : Pattern l} {G : CliqueGraph n s k} {S : Finset (V l n)}

/-- Both copies of a repeated label meet every remaining vertex. A missing
base edge would therefore give a triangle of pattern edges. -/
private theorem removePair (cl : RedClique P G S) (cap : Bounded G S b)
    (bad : ¬ Set.InjOn Prod.snd (S : Set (V l n))) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u.2 = v.2 ∧ edge P u v = true ∧
      let Q := S \ {u,v}
      S.card = Q.card + 2 ∧ RedClique P G Q ∧ (∀ y ∈ Q, G.red u.2 y.2 = true) ∧
      ∀ A ⊆ Q, Old G A → A.card + 1 ≤ b := by
  unfold Set.InjOn at bad
  push Not at bad
  obtain ⟨u,hu,v,hv,e,ne⟩ := bad
  change u.2 = v.2 at e
  have uv : edge P u v := by simpa [merged,e,G.loopless] using cl u hu v hv ne
  let Q := S \ {u,v}
  have sub : Q ⊆ S := sdiff_subset
  have adj (y) (hy : y ∈ Q) : G.red u.2 y.2 = true := by
    obtain ⟨ys,out⟩ := mem_sdiff.mp hy
    simp only [mem_insert,mem_singleton,not_or] at out
    by_contra! miss
    have uy := cl u hu y ys (Ne.symm out.1)
    have vy := cl v hv y ys (Ne.symm out.2)
    simp only [merged,← e,miss,Bool.false_or] at uy vy
    exact Copies.noTriangle P u v y uv uy vy
  refine ⟨u,hu,v,hv,ne,e,uv,?_,fun x hx y hy => cl x (sub hx) y (sub hy),adj,?_⟩
  · have pair : ({u,v} : Finset _) ⊆ S := insert_subset hu (singleton_subset_iff.mpr hv)
    rw [card_sdiff_of_subset pair,card_pair ne,Nat.sub_add_cancel]
    simpa [ne] using card_le_card pair
  intro A ha a
  have out : u ∉ A := fun h => (mem_sdiff.mp (ha h)).2 (mem_insert_self _ _)
  have size := cap _ (insert_subset hu (ha.trans sub))
    (CopyLift.insertOld a fun y hy => adj y (ha hy))
  rwa [card_insert_of_notMem out] at size

/-- Separate the first repeated pair so that zero removed pairs identifies
the original vertex set. -/
private theorem reduceLabels (cl : RedClique P G S) (cap : Bounded G S b) :
    ∃ (Q : Finset (V l n)) (r : ℕ), S.card = 2 * r + Q.card ∧ RedClique P G Q ∧
      Set.InjOn Prod.snd (Q : Set (V l n)) ∧ (r = 0 → Q = S) ∧
      ∀ A ⊆ Q, Old G A → A.card + r ≤ b := by
  by_cases inj : Set.InjOn Prod.snd (S : Set (V l n))
  · exact ⟨S,0,by simp,cl,inj,fun _ => rfl,cap⟩
  obtain ⟨u,_,v,_,_,_,_,sz,red,_,bound⟩ := removePair cl cap inj
  obtain ⟨Q,r,eq,h,unique,extend⟩ := CopyLift.decompose P G (S \ {u,v}) red
  refine ⟨Q,r+1,by omega,h,unique,by simp,?_⟩
  intro A ha a
  obtain ⟨B,hb,_,old,size⟩ := extend A ha a
  have := bound B hb old
  omega

end

/-- The two layers at cyclic distance two starting at i. -/
def fivePair (S : Finset (V 5 n)) (i : Fin 5) : Finset (V 5 n) :=
  S.filter (fun x => x.1 = i ∨ x.1 = i + 2)

def fiveCount (S : Finset (V 5 n)) (i : Fin 5) : ℕ := (S.filter (fun x => x.1 = i)).card

private theorem fiveTotal (S : Finset (V 5 n)) : S.card = ∑ i, fiveCount S i :=
  card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)

private theorem pairSize (S : Finset (V 5 n)) (i : Fin 5) :
    (fivePair S i).card = fiveCount S i + fiveCount S (i + 2) := by
  unfold fivePair fiveCount
  rw [filter_or,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  exact (show ∀ a : Fin 5, a ≠ a + 2 by decide +kernel) i
    ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

section
variable {G : CliqueGraph n s k} {S : Finset (V 5 n)}

private theorem pairOld (cl : RedClique five G S)
    (inj : Set.InjOn Prod.snd (S : Set (V 5 n))) (i : Fin 5) : Old G (fivePair S i) := by
  have miss : ∀ i j z : Fin 5, (j = i ∨ j = i + 2) → (z = i ∨ z = i + 2) →
      five.arc j z = false := by decide +kernel
  exact CopyLift.oldOn cl inj (filter_subset _ _) fun _ hx _ hy =>
    miss i _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2

private theorem pairCap {r : ℕ} (cl : RedClique five G S)
    (inj : Set.InjOn Prod.snd (S : Set (V 5 n)))
    (cap : ∀ A ⊆ S, Old G A → A.card + r ≤ b) (i : Fin 5) :
    fiveCount S i + fiveCount S (i + 2) + r ≤ b := by
  rw [← pairSize]
  exact cap _ (filter_subset _ _) (pairOld cl inj i)

def FiveBalanced (G : CliqueGraph n s k) (S : Finset (V 5 n)) (t : ℕ) : Prop :=
  Set.InjOn Prod.snd (S : Set (V 5 n)) ∧ (∀ i, fiveCount S i = t) ∧
    ∀ i, (fivePair S i).card = 2 * t ∧ Old G (fivePair S i)

private theorem balanced (sz : S.card = 5 * t) (cl : RedClique five G S)
    (cap : Bounded G S (2 * t)) : FiveBalanced G S t := by
  obtain ⟨Q,r,eq,h,inj,zero,bound⟩ := reduceLabels cl cap
  have total := fiveTotal Q
  rw [Fin.sum_univ_five] at total
  have le := pairCap h inj bound
  have a : fiveCount Q 0 + fiveCount Q 2 + r ≤ 2 * t := le 0
  have b : fiveCount Q 1 + fiveCount Q 3 + r ≤ 2 * t := le 1
  have c : fiveCount Q 2 + fiveCount Q 4 + r ≤ 2 * t := le 2
  have d : fiveCount Q 3 + fiveCount Q 0 + r ≤ 2 * t := le 3
  have e : fiveCount Q 4 + fiveCount Q 1 + r ≤ 2 * t := le 4
  have same := zero (by omega)
  subst Q
  have counts (i : Fin 5) : fiveCount S i = t := by
    have cases : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide +kernel
    rcases cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨inj,counts,fun i => ⟨?_,pairOld cl inj i⟩⟩
  rw [pairSize,counts,counts,two_mul]

end

/-- The least label can be adjoined to any old clique outside its outgoing arcs. -/
private theorem adjoinLeast {P : Pattern l} {G : CliqueGraph n s k}
    {S A : Finset (V l n)} {x : V l n} (cl : RedClique P G S)
    (inj : Set.InjOn Prod.snd (S : Set (V l n))) (hx : x ∈ S) (least : ∀ y ∈ S, x.2 ≤ y.2)
    (sub : A ⊆ S) (old : Old G A) (out : x ∉ A) (miss : ∀ y ∈ A, P.arc x.1 y.1 = false) :
    Old G (insert x A) := by
  apply CopyLift.insertOld old
  intro y hy
  have ne : x ≠ y := fun e => out (e.symm ▸ hy)
  have lt : x.2 < y.2 := lt_of_le_of_ne (least y (sub hy)) fun e => ne (inj hx (sub hy) e)
  simpa [merged,edge,lt,miss y hy] using cl x hx y (sub hy) ne

private theorem noBalanced {G : CliqueGraph n s k} {S : Finset (V 5 n)}
    (cl : RedClique five G S) (cap : Bounded G S (2 * t))
    (nonempty : S.Nonempty) (bal : FiveBalanced G S t) : False := by
  obtain ⟨x,hx,least⟩ := exists_min_image S Prod.snd nonempty
  let i := x.1 + 2
  have sub : fivePair S i ⊆ S := filter_subset _ _
  have out : x ∉ fivePair S i := fun h =>
    (show ∀ j : Fin 5, ¬ (j = j + 2 ∨ j = j + 2 + 2) by decide +kernel) _ (mem_filter.mp h).2
  have miss : ∀ j z : Fin 5, (z = j + 2 ∨ z = j + 2 + 2) → five.arc j z = false := by
    decide +kernel
  obtain ⟨sz,old⟩ := bal.2.2 i
  have big := adjoinLeast cl bal.1 hx least sub old out fun _ hy => miss _ _ (mem_filter.mp hy).2
  have bound := cap _ (insert_subset hx sub) big
  rw [card_insert_of_notMem out,sz] at bound
  omega

theorem five_copy_odd_s_extremal_profile (G : CliqueGraph n (2 * t + 1) k)
    (S : Finset (V 5 n)) (sz : S.card = 5 * t) (cl : RedClique five G S) :
    FiveBalanced G S t :=
  balanced sz cl (baseBound G S)

def FiveOddObstruction (G : CliqueGraph n (2 * t + 1) k) (S : Finset (V 5 n)) : Prop :=
  S.card = 5 * t ∧ RedClique five G S ∧ FiveBalanced G S t

/-- The two layers at offsets two and four from the least label are full.
Adjoining the least label would give an old clique of order 2t + 1. -/
theorem five_copy_odd_s_obstruction_free (ht : 1 ≤ t) (G : CliqueGraph n (2 * t + 1) k)
    (S : Finset (V 5 n)) : ¬ FiveOddObstruction G S := by
  rintro ⟨sz,cl,bal⟩
  exact noBalanced cl (baseBound G S) (card_pos.mp (by omega)) bal

/-- A unique adjacent pair of layers carries the two excess vertices. -/
def FiveAdjacent (S : Finset (V 5 n)) (t : ℕ) : Prop :=
  ∃! j : Fin 5, ∀ i, fiveCount S i = if i = j ∨ i = j + 1 then t + 1 else t

private theorem adjacentCounts {c : Fin 5 → ℕ} (size : ∑ i, c i = 5 * t + 2)
    (cap : ∀ i, c i + c (i + 2) ≤ 2 * t + 1) :
    ∃! j : Fin 5, ∀ i, c i = if i = j ∨ i = j + 1 then t + 1 else t := by
  have slack : ∑ i, (c i + c (i + 2)) < ∑ _ : Fin 5, (2 * t + 1) := by
    have rot : ∑ i, c (i + 2) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight 2) c
    rw [sum_add_distrib,rot,size]
    simp
    omega
  obtain ⟨p,_,low⟩ := exists_lt_of_sum_lt slack
  let w := fun i => c (p + i)
  have total : ∑ i, w i = 5 * t + 2 := (Equiv.sum_comp (Equiv.addLeft p) c).trans size
  rw [Fin.sum_univ_five] at total
  have le (i : Fin 5) : w i + w (i + 2) ≤ 2 * t + 1 := by
    unfold w
    rw [← add_assoc]
    exact cap _
  have a : w 0 + w 2 < 2 * t + 1 := by simpa [w] using low
  have b : w 1 + w 3 ≤ 2 * t + 1 := le 1
  have d : w 2 + w 4 ≤ 2 * t + 1 := le 2
  have e : w 3 + w 0 ≤ 2 * t + 1 := le 3
  have f : w 4 + w 1 ≤ 2 * t + 1 := le 4
  have sol (i : Fin 5) : w i = if i = 3 ∨ i = 4 then t + 1 else t := by
    have cases : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide +kernel
    rcases cases i with rfl|rfl|rfl|rfl|rfl <;>
      (first | rw [if_pos (by decide +kernel)] | rw [if_neg (by decide +kernel)]) <;> omega
  have existsHigh : ∃ j : Fin 5, ∀ i, c i = if i = j ∨ i = j + 1 then t + 1 else t := by
    refine ⟨p+3, fun i => ?_⟩
    obtain ⟨z,rfl⟩ := (Equiv.addLeft p).surjective i
    change w z = if p+z = p+3 ∨ p+z = p+3+1 then t+1 else t
    simp only [sol,add_assoc p 3 1,add_right_inj]
    rfl
  obtain ⟨j,hj⟩ := existsHigh
  refine ⟨j,hj,fun z hz => ?_⟩
  have mem (i) (eq : c i = t + 1) : i = j ∨ i = j + 1 := by
    rw [hj] at eq
    split at eq
    · assumption
    omega
  exact (show ∀ u v : Fin 5, (u = v ∨ u = v + 1) → (u + 1 = v ∨ u + 1 = v + 1) → u = v
    by decide +kernel) z j (mem z (by simp [hz])) (mem (z + 1) (by simp [hz]))

/-- Removing the tied pair leaves a balanced clique in its common base neighborhood. -/
def FiveRepeated (G : CliqueGraph n (2 * t + 2) k) (S : Finset (V 5 n)) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u.2 = v.2 ∧ edge five u v = true ∧
    let Q := S \ {u,v}
    Q.card = 5 * t ∧ FiveBalanced G Q t ∧ ∀ y ∈ Q, G.red u.2 y.2 = true

/-- At the even threshold a tie is possible only at the endpoint s = 2. -/
theorem five_copy_even_s_extremal_profile (G : CliqueGraph n (2 * t + 2) k)
    (S : Finset (V 5 n)) (sz : S.card = 5 * t + 2) (cl : RedClique five G S) :
    (Set.InjOn Prod.snd (S : Set (V 5 n)) ∧ FiveAdjacent S t) ∨
      (FiveRepeated G S ∧ t = 0) := by
  by_cases inj : Set.InjOn Prod.snd (S : Set (V 5 n))
  · left
    refine ⟨inj,adjacentCounts ((fiveTotal S).symm.trans sz) ?_⟩
    exact pairCap (r := 0) cl inj (baseBound G S)
  obtain ⟨u,hu,v,hv,ne,e,uv,eq,red,adj,bound⟩ := removePair cl (baseBound G S) inj
  have size : (S \ {u,v}).card = 5 * t := by omega
  have cap : Bounded G (S \ {u,v}) (2 * t) := by
    intro A sub old
    have := bound A sub old
    omega
  have bal := balanced size red cap
  refine Or.inr ⟨⟨u,hu,v,hv,ne,e,uv,size,bal,adj⟩,?_⟩
  by_contra ht
  exact noBalanced red cap (card_pos.mp (by omega)) bal

theorem five_copy_even_s_injective (ht : 1 ≤ t) (G : CliqueGraph n (2 * t + 2) k)
    (S : Finset (V 5 n)) (sz : S.card = 5 * t + 2) (cl : RedClique five G S) :
    Set.InjOn Prod.snd (S : Set (V 5 n)) ∧ FiveAdjacent S t :=
  (five_copy_even_s_extremal_profile G S sz cl).resolve_right fun h => (Nat.ne_of_gt ht) h.2

def FiveEvenObstruction (G : CliqueGraph n (2 * t + 2) k) (S : Finset (V 5 n)) : Prop :=
  S.card = 5 * t + 2 ∧ RedClique five G S ∧
    ((Set.InjOn Prod.snd (S : Set (V 5 n)) ∧ FiveAdjacent S t) ∨ FiveRepeated G S)

/-- The two blocks contribute to the same three cyclic positions. -/
def sixFiber (S : Finset (V 6 n)) (i : Fin 3) : Finset (V 6 n) :=
  S.filter (fun y => pos y.1 = i)

def SixAt (G : CliqueGraph n s k) (S : Finset (V 6 n)) (x : V 6 n) : Prop :=
  let p := pos x.1
  let T := sixFiber S
  (T p).card = s - 1 ∧ (T (p + 1)).card = s - 1 ∧ (T (p + 2)).card = s - 2 ∧
    Old G (T p) ∧ Old G (T (p + 1)) ∧ Old G (insert x (T (p + 2)))

def SixProfile (G : CliqueGraph n s k) (S : Finset (V 6 n)) : Prop :=
  Set.InjOn Prod.snd (S : Set (V 6 n)) ∧ S.Nonempty ∧
    ∀ x ∈ S, (∀ y ∈ S, x.2 ≤ y.2) → SixAt G S x

/-- At order two the other possibility is a tie between opposite blocks. -/
def SixTie (S : Finset (V 6 n)) : Prop :=
  ∃ u v : V 6 n, S = {u,v} ∧ u.2 = v.2 ∧ block u.1 ≠ block v.1

private theorem sixPositions {G : CliqueGraph n s k} {S : Finset (V 6 n)} {r : ℕ}
    (sz : 2 * r + S.card = 3 * s - 4) (cl : RedClique (pattern k) G S)
    (inj : Set.InjOn Prod.snd (S : Set (V 6 n)))
    (cap : ∀ A ⊆ S, Old G A → A.card + r ≤ s - 1)
    (x : V 6 n) (hx : x ∈ S) (least : ∀ y ∈ S, x.2 ≤ y.2) :
    r = 0 ∧ SixAt G S x := by
  let T := sixFiber S
  let p := pos x.1
  have sub (i) : T i ⊆ S := filter_subset _ _
  have old (i) : Old G (T i) := by
    apply CopyLift.oldOn cl inj (sub i)
    intro u hu v hv
    apply Bool.eq_false_iff.mpr
    intro arc
    have eq := CopyLift.nextPos k _ _ arc
    rw [(mem_filter.mp hu).2,(mem_filter.mp hv).2] at eq
    exact (show ∀ j : Fin 3, j ≠ j + 1 by decide +kernel) i eq
  have out : x ∉ T (p + 2) := fun h =>
    (show ∀ j : Fin 3, j ≠ j + 2 by decide +kernel) p (mem_filter.mp h).2
  have larger : Old G (insert x (T (p + 2))) := by
    apply adjoinLeast cl inj hx least (sub _) (old _) out
    intro y hy
    apply Bool.eq_false_iff.mpr
    intro arc
    have eq := (CopyLift.nextPos k _ _ arc).symm.trans (mem_filter.mp hy).2
    exact (show ∀ j : Fin 3, j + 1 ≠ j + 2 by decide +kernel) p eq
  have a := cap _ (sub p) (old p)
  have b := cap _ (sub (p + 1)) (old (p + 1))
  have d := cap _ (insert_subset hx (sub (p + 2))) larger
  rw [card_insert_of_notMem out] at d
  have total : S.card = ∑ i : Fin 3, (T (p + i)).card := by
    have count : S.card = ∑ i, (T i).card :=
      card_eq_sum_card_fiberwise (f := fun y : V 6 n => pos y.1) (fun _ _ => mem_univ _)
    exact count.trans (Equiv.sum_comp (Equiv.addLeft p) (fun i => (T i).card)).symm
  rw [Fin.sum_univ_three,add_zero] at total
  have posCard := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  dsimp only [T,p] at a b d total
  refine ⟨?_,?_,?_,?_,old p,old (p + 1),larger⟩ <;> omega

private theorem sameLabelEdge (k : ℕ) {u v : V 6 n} (e : u.2 = v.2) :
    edge (pattern k) u v = true ↔ block u.1 ≠ block v.1 := by
  have tie : ∀ i j, (pattern k).tie i j = true ↔ block i ≠ block j := by
    unfold pattern CopyLift.pattern
    split <;> decide +kernel
  simp [edge,e,tie]

theorem six_copy_all_s_extremal_profile (hs : 2 ≤ s) (G : CliqueGraph n s k)
    (S : Finset (V 6 n)) (sz : S.card = 3 * s - 4) (cl : RedClique (pattern k) G S) :
    SixProfile G S ∨ (s = 2 ∧ SixTie S) := by
  by_cases inj : Set.InjOn Prod.snd (S : Set (V 6 n))
  · left
    refine ⟨inj,card_pos.mp (by omega),fun x hx least => ?_⟩
    exact (sixPositions (r := 0) (by simpa using sz) cl inj (baseBound G S) x hx least).2
  obtain ⟨Q,r,eq,red,unique,zero,cap⟩ := reduceLabels cl (baseBound G S)
  by_cases nonempty : Q.Nonempty
  · obtain ⟨x,hx,least⟩ := exists_min_image Q Prod.snd nonempty
    have h := (sixPositions (eq.symm.trans sz) red unique cap x hx least).1
    exact (inj (zero h ▸ unique)).elim
  have emp := not_nonempty_iff_eq_empty.mp nonempty
  have limit := cap ∅ (empty_subset _) (by intro x hx; simp at hx)
  rw [emp,card_empty] at eq
  rw [card_empty] at limit
  have two : s = 2 := by omega
  obtain ⟨u,hu,v,hv,ne,e,uv,_⟩ := removePair cl (baseBound G S) inj
  refine Or.inr ⟨two,u,v,?_,e,(sameLabelEdge k e).mp uv⟩
  apply Eq.symm
  exact eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    (by rw [card_pair ne]; omega)

theorem six_copy_injective_profile (hs : 3 ≤ s) (G : CliqueGraph n s k)
    (S : Finset (V 6 n)) (sz : S.card = 3 * s - 4) (cl : RedClique (pattern k) G S) :
    SixProfile G S :=
  (six_copy_all_s_extremal_profile (by omega) G S sz cl).resolve_right fun h => by omega

def SixObstruction (G : CliqueGraph n s k) (S : Finset (V 6 n)) : Prop :=
  S.card = 3 * s - 4 ∧ RedClique (pattern k) G S ∧ (SixProfile G S ∨ (s = 2 ∧ SixTie S))

/-- Each base vertex at s = 2 gives an extremal red edge with a repeated label. -/
theorem six_copy_tied_edge (G : CliqueGraph n 2 k) (a : Fin n) :
    ∃ S : Finset (V 6 n), SixObstruction G S ∧ ¬ Set.InjOn Prod.snd (S : Set (V 6 n)) := by
  let u : V 6 n := (0,a)
  let v : V 6 n := (3,a)
  have ne : u ≠ v := fun h => (show (0 : Fin 6) ≠ 3 by decide +kernel) (congrArg Prod.fst h)
  have diff : block u.1 ≠ block v.1 := show block 0 ≠ block 3 by decide +kernel
  have uv := (sameLabelEdge k (u := u) (v := v) rfl).mpr diff
  have vu := (Copies.flip (pattern k) v u).trans uv
  refine ⟨{u,v},⟨card_pair ne,?_,Or.inr ⟨rfl,u,v,rfl,rfl,diff⟩⟩,?_⟩
  · simp [RedClique,merged,uv,vu]
  intro inj
  exact ne (inj (by simp) (by simp) rfl)

theorem six_copy_s_two_counterexample :
    ∃ (G : CliqueGraph 1 2 2) (S : Finset (V 6 1)),
      SixObstruction G S ∧ ¬ Set.InjOn Prod.snd (S : Set (V 6 1)) := by
  have small (S : Finset (Fin 1)) (h : S.card = 2) : False := by
    have le := card_le_univ S
    simp [h] at le
  let G : CliqueGraph 1 2 2 :=
    { red := fun _ _ => false
      loopless := fun _ => rfl
      symm := fun _ _ => rfl
      noRed := fun S sz => (small S sz).elim
      noBlue := fun S sz => (small S sz).elim }
  exact ⟨G,six_copy_tied_edge G 0⟩

theorem five_odd_obstruction_iff (G : CliqueGraph n (2 * t + 1) k) (S : Finset (V 5 n)) :
    FiveOddObstruction G S ↔ S.card = 5 * t ∧ RedClique five G S :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨sz,cl⟩ => ⟨sz,cl,five_copy_odd_s_extremal_profile G S sz cl⟩⟩

theorem five_even_obstruction_iff (G : CliqueGraph n (2 * t + 2) k) (S : Finset (V 5 n)) :
    FiveEvenObstruction G S ↔ S.card = 5 * t + 2 ∧ RedClique five G S :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨sz,cl⟩ =>
    ⟨sz,cl,(five_copy_even_s_extremal_profile G S sz cl).imp_right And.left⟩⟩

theorem six_obstruction_iff (hs : 2 ≤ s) (G : CliqueGraph n s k) (S : Finset (V 6 n)) :
    SixObstruction G S ↔ S.card = 3 * s - 4 ∧ RedClique (pattern k) G S :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨sz,cl⟩ => ⟨sz,cl,six_copy_all_s_extremal_profile hs G S sz cl⟩⟩

private def deleteLift (P : Pattern l) (G : CliqueGraph n s k) (H : Finset (V l n))
    (hit : HitsCliques H (fun x y => merged P G x y = true) m)
    (blue : ∀ T : Finset (V l n), T.card = k + 3 →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → merged P G x y = false)) :
    CliqueGraph (l * n - H.card) m (k + 3) :=
  letI : LinearOrder (V l n) :=
    LinearOrder.lift' (finProdFinEquiv : V l n ≃ Fin (l * n)) finProdFinEquiv.injective
  have count : Hᶜ.card = l * n - H.card := by
    rw [card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  let f := keep H count
  { red := fun x y => merged P G (f x) (f y)
    loopless := fun x => by simp [merged,edge,P.diag,G.loopless]
    symm := fun x y => by unfold merged; rw [G.symm,Copies.flip]
    noRed := avoidHits H count hit
    noBlue := Copies.pull f (fun x y => merged P G x y = false) blue }

def r_five_copy_odd_s_deletion (G : CliqueGraph n (2 * t + 1) k) (H : Finset (V 5 n))
    (hit : ∀ S, FiveOddObstruction G S → (S ∩ H).Nonempty) :
    CliqueGraph (5 * n - H.card) (5 * t) (k + 3) :=
  deleteLift five G H (fun S sz cl => hit S ((five_odd_obstruction_iff G S).mpr ⟨sz,cl⟩))
    (Copies.blue five G Copies.fiveBound)

/-- For odd red bounds at least three, all five copies can be retained. -/
def r_five_copy_odd_s (ht : 1 ≤ t) (G : CliqueGraph n (2 * t + 1) k) :
    CliqueGraph (5 * n) (5 * t) (k + 3) :=
  CopyLift.lift five G (fun S sz cl => five_copy_odd_s_obstruction_free ht G S
    ((five_odd_obstruction_iff G S).mpr ⟨sz,cl⟩)) Copies.fiveBound

def r_10_k_add_3_five_copy_deletion (G : CliqueGraph n 5 k) (H : Finset (V 5 n))
    (hit : ∀ S, FiveOddObstruction (t := 2) G S → (S ∩ H).Nonempty) :
    CliqueGraph (5 * n - H.card) 10 (k + 3) :=
  r_five_copy_odd_s_deletion (t := 2) G H hit

def r_15_k_add_3_five_copy_deletion (G : CliqueGraph n 7 k) (H : Finset (V 5 n))
    (hit : ∀ S, FiveOddObstruction (t := 3) G S → (S ∩ H).Nonempty) :
    CliqueGraph (5 * n - H.card) 15 (k + 3) :=
  r_five_copy_odd_s_deletion (t := 3) G H hit

def r_five_copy_even_s_deletion (G : CliqueGraph n (2 * t + 2) k) (H : Finset (V 5 n))
    (hit : ∀ S, FiveEvenObstruction G S → (S ∩ H).Nonempty) :
    CliqueGraph (5 * n - H.card) (5 * t + 2) (k + 3) :=
  deleteLift five G H (fun S sz cl => hit S ((five_even_obstruction_iff G S).mpr ⟨sz,cl⟩))
    (Copies.blue five G Copies.fiveBound)

def r_12_k_add_3_five_copy_deletion (G : CliqueGraph n 6 k) (H : Finset (V 5 n))
    (hit : ∀ S, FiveEvenObstruction (t := 2) G S → (S ∩ H).Nonempty) :
    CliqueGraph (5 * n - H.card) 12 (k + 3) :=
  r_five_copy_even_s_deletion (t := 2) G H hit

def r_six_copy_all_s_deletion (hs : 2 ≤ s) (G : CliqueGraph n s k) (H : Finset (V 6 n))
    (hit : ∀ S, SixObstruction G S → (S ∩ H).Nonempty) :
    CliqueGraph (6 * n - H.card) (3 * s - 4) (k + 3) :=
  deleteLift (pattern k) G H (fun S sz cl => hit S ((six_obstruction_iff hs G S).mpr ⟨sz,cl⟩))
    (Copies.blue _ G CopyLift.blueSix)

def r_six_copy_all_s_obstruction_free (hs : 2 ≤ s) (G : CliqueGraph n s k)
    (free : ¬ ∃ S, SixObstruction G S) :
    CliqueGraph (6 * n) (3 * s - 4) (k + 3) :=
  CopyLift.lift (pattern k) G (fun S sz cl =>
    free ⟨S,(six_obstruction_iff hs G S).mpr ⟨sz,cl⟩⟩) CopyLift.blueSix

def r_5_k_add_3_six_copy_deletion (G : CliqueGraph n 3 k) (H : Finset (V 6 n))
    (hit : ∀ S, SixObstruction G S → (S ∩ H).Nonempty) :
    CliqueGraph (6 * n - H.card) 5 (k + 3) :=
  r_six_copy_all_s_deletion (by decide +kernel) G H hit

def r_8_k_add_3_six_copy_deletion (G : CliqueGraph n 4 k) (H : Finset (V 6 n))
    (hit : ∀ S, SixObstruction G S → (S ∩ H).Nonempty) :
    CliqueGraph (6 * n - H.card) 8 (k + 3) :=
  r_six_copy_all_s_deletion (by decide +kernel) G H hit

def r_11_k_add_3_six_copy_deletion (G : CliqueGraph n 5 k) (H : Finset (V 6 n))
    (hit : ∀ S, SixObstruction G S → (S ∩ H).Nonempty) :
    CliqueGraph (6 * n - H.card) 11 (k + 3) :=
  r_six_copy_all_s_deletion (by decide +kernel) G H hit

def r_14_k_add_3_six_copy_deletion (G : CliqueGraph n 6 k) (H : Finset (V 6 n))
    (hit : ∀ S, SixObstruction G S → (S ∩ H).Nonempty) :
    CliqueGraph (6 * n - H.card) 14 (k + 3) :=
  r_six_copy_all_s_deletion (by decide +kernel) G H hit

/-- Deletion in the three-color lift preserves the triangle bound and both inherited bounds. -/
def r_3_s_k_add_3_six_copy_deletion (G : CliqueGraph n s k) (H : Finset (V 6 n)) :
    Color3Graph (6 * n - H.card) 3 s (k + 3) := by
  simpa only [card_map] using
    (r_3_s_k_add_3_six_copy n s k G).deleteSet (H.map finProdFinEquiv.toEmbedding)

theorem r_10_26_ge_3301 : Nonempty (CliqueGraph 3300 10 26) :=
  r_5_23_ge_661.map (r_five_copy_odd_s (t := 2) (by decide +kernel))

theorem r_15_25_ge_6301 : Nonempty (CliqueGraph 6300 15 25) :=
  r_7_22_ge_1261.map (r_five_copy_odd_s (t := 3) (by decide +kernel))
