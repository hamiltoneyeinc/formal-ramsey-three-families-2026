import UnconditionalR5_23_Lean
import UnconditionalR7_22_Lean

open Finset Copies
open private Copies.Avoids Copies.Avoids.same Copies.Avoids.diff Copies.blue Copies.pull
  Copies.count Copies.fiveBound Copies.sixBound Copies.noTriangle from ClassicalCopyLifts

variable {l n s k m : ℕ}

namespace CopyLift

/-- At k = 3, opposite full blocks on two blue-adjacent labels would give
six blue vertices. A directed six-cycle meets every ordered pair of blocks
and still advances the position by one modulo three. -/
private def cycleSix : Pattern 6 where
  tie := six.tie
  arc i j := i + 1 == j
  symm := six.symm
  diag := six.diag
  free := by decide +kernel

private def pattern (k : ℕ) : Pattern 6 := if 4 ≤ k then six else cycleSix

private theorem nextPos (k : ℕ) (i j : Fin 6) :
    (pattern k).arc i j → pos j = pos i + 1 := by
  unfold pattern
  split
  · exact (show ∀ a b, six.arc a b → pos b = pos a + 1 by decide +kernel) i j
  · exact (show ∀ a b, cycleSix.arc a b → pos b = pos a + 1 by decide +kernel) i j

private theorem blueSix (T : Finset (V 6 n)) (small : (T.image Prod.snd).card < k)
    (h : Copies.Avoids (pattern k) T) : T.card < k + 3 := by
  by_cases hk : 4 ≤ k
  · rw [pattern, if_pos hk] at h
    exact Copies.sixBound hk T small h
  rw [pattern, if_neg hk] at h
  let L := fun b => univ.filter (fun i => block i = b)
  have size : ∀ b, (L b).card = 3 := by unfold L; decide +kernel
  have within (x : Fin n) : ∃ b, layers T x ⊆ L b := by
    by_cases hx : (layers T x).Nonempty
    · obtain ⟨i,hi⟩ := hx
      refine ⟨block i, fun j hj => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      simpa [cycleSix, six] using Copies.Avoids.same h x j hj i hi
    exact ⟨0,fun i hi => (hx ⟨i,hi⟩).elim⟩
  have cap (x) : (layers T x).card ≤ 3 := by
    obtain ⟨b,hb⟩ := within x
    exact (card_le_card hb).trans_eq (size b)
  have pair (x y : Fin n) (lt : x < y) : (layers T x).card + (layers T y).card < 6 := by
    by_contra! big
    obtain ⟨b,hb⟩ := within x
    obtain ⟨c,hc⟩ := within y
    have ex := eq_of_subset_of_card_le hb (by rw [size]; have := cap y; omega)
    have ey := eq_of_subset_of_card_le hc (by rw [size]; have := cap x; omega)
    have hit : ∀ b c, ∃ i ∈ L b, ∃ j ∈ L c, cycleSix.arc i j = true := by
      unfold L
      decide +kernel
    obtain ⟨i,hi,j,hj,e⟩ := hit b c
    rw [← ex] at hi
    rw [← ey] at hj
    exact Bool.false_ne_true ((Copies.Avoids.diff h x y lt i hi j hj).symm.trans e)
  rw [Copies.count]
  by_cases two : (T.image Prod.snd).card = 2
  · obtain ⟨x,y,d,e⟩ := card_eq_two.mp two
    rw [e, sum_pair d]
    rcases lt_or_gt_of_ne d with lt|lt
    · have := pair x y lt
      omega
    have := pair y x lt
    omega
  have total := sum_le_sum (s := T.image Prod.snd) (fun x _ => cap x)
  simp only [sum_const, smul_eq_mul] at total
  omega

private def Old (G : CliqueGraph n s k) (A : Finset (V l n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.red x.2 y.2 = true

private theorem insertOld {G : CliqueGraph n s k} {A : Finset (V l n)} {x : V l n}
    (h : Old G A) (adj : ∀ y ∈ A, G.red x.2 y.2 = true) : Old G (insert x A) := by
  intro u hu v hv d
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · exact (d rfl).elim
  · exact adj _ b
  · rw [G.symm]; exact adj _ a
  · exact h u a v b d

private theorem oldSize {G : CliqueGraph n s k} {B : Finset (V l n)}
    (h : Old G B) : B.card < s := by
  have inj : Set.InjOn Prod.snd (B : Set (V l n)) := by
    intro x hx y hy e
    by_contra d
    have a := h x hx y hy d
    rw [show x.2 = y.2 from e, G.loopless] at a
    contradiction
  rw [← card_image_iff.mpr inj]
  by_contra! big
  obtain ⟨C,sub,size⟩ := exists_subset_card_eq big
  apply G.noRed C size
  intro x hx y hy d
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (sub hx)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (sub hy)
  exact h u hu v hv (fun e => d (congrArg Prod.snd e))

/-- Remove the two copies of each repeated label. Every old clique on the
remaining vertices extends by one representative of each removed pair. -/
private theorem decompose (P : Pattern l) (G : CliqueGraph n s k)
    (S : Finset (V l n)) (h : RedClique P G S) :
    ∃ (Q : Finset (V l n)) (r : ℕ), S.card = 2 * r + Q.card ∧ RedClique P G Q ∧
      Set.InjOn Prod.snd (Q : Set (V l n)) ∧
      ∀ A ⊆ Q, Old G A → ∃ B ⊆ S, A ⊆ B ∧ Old G B ∧ B.card = A.card + r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases inj : Set.InjOn Prod.snd (S : Set (V l n))
    · exact ⟨S,0,by simp,h,inj,fun A sub a => ⟨A,sub,Subset.rfl,a,rfl⟩⟩
    unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨u,hu,v,hv,e,d⟩ := inj
    change u.2 = v.2 at e
    let T := (S.erase u).erase v
    have smaller : T ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hu)
    have sub := smaller.1
    have uv : edge P u v := by simpa [merged,e,G.loopless] using h u hu v hv d
    have adj (x) (hx : x ∈ T) : G.red u.2 x.2 = true := by
      obtain ⟨xv,xt⟩ := mem_erase.mp hx
      obtain ⟨xu,xs⟩ := mem_erase.mp xt
      by_contra! miss
      have ux := h u hu x xs xu.symm
      have vx := h v hv x xs xv.symm
      simp only [merged,← e,miss,Bool.false_or] at ux vx
      exact Copies.noTriangle P u v x uv ux vx
    obtain ⟨Q,r,sz,cl,unique,extend⟩ := ih T smaller
      (fun x hx y hy => h x (sub hx) y (sub hy))
    refine ⟨Q,r+1,?_,cl,unique,?_⟩
    · have tc : T.card = S.card - 1 - 1 := by
        unfold T
        rw [card_erase_of_mem (mem_erase.mpr ⟨d.symm,hv⟩),card_erase_of_mem hu]
      have big := one_lt_card.mpr ⟨u,hu,v,hv,d⟩
      omega
    intro A ha a
    obtain ⟨B,hb,ab,b,bc⟩ := extend A ha a
    have out : u ∉ B := fun m => (mem_erase.mp (mem_erase.mp (hb m)).2).1 rfl
    refine ⟨insert u B,insert_subset hu (hb.trans sub),ab.trans (subset_insert _ _),
      insertOld b (fun y hy => adj y (hb hy)),?_⟩
    rw [card_insert_of_notMem out,bc,add_assoc]

private theorem oldOn {P : Pattern l} {G : CliqueGraph n s k} {Q A : Finset (V l n)}
    (cl : RedClique P G Q) (inj : Set.InjOn Prod.snd (Q : Set (V l n))) (sub : A ⊆ Q)
    (miss : ∀ x ∈ A, ∀ y ∈ A, P.arc x.1 y.1 = false) : Old G A := by
  intro x hx y hy d
  have ne : x.2 ≠ y.2 := fun e => d (inj (sub hx) (sub hy) e)
  have joined := cl x (sub hx) y (sub hy) d
  rcases lt_or_gt_of_ne ne with lt|lt
  · simpa [merged,edge,lt,miss x hx y hy] using joined
  simpa [merged,edge,lt,not_lt.mpr lt.le,miss y hy x hx] using joined

/-- Each pair of nonconsecutive layers counts at most s − 1 old labels
including the repeated labels. Each singleton occurs in two pairs. -/
private theorem redFive (G : CliqueGraph n s k) (hs : 2 ≤ s) (S : Finset (V 5 n))
    (size : S.card = 5 * (s - 1) / 2 + 1) (h : RedClique five G S) : False := by
  obtain ⟨Q,r,sz,cl,inj,extend⟩ := decompose five G S h
  let inPair := fun (i j : Fin 5) => j = i ∨ j = i + 2
  have miss : ∀ i j t, inPair i j → inPair i t → five.arc j t = false := by
    unfold inPair
    decide +kernel
  have cap (i : Fin 5) : (Q.filter (fun x => inPair i x.1)).card + r ≤ s - 1 := by
    have sub := filter_subset (fun x => inPair i x.1) Q
    have a := oldOn cl inj sub (fun _ hx _ hy => miss i _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    obtain ⟨B,_,_,b,bc⟩ := extend _ sub a
    have := oldSize b
    omega
  have twice : ∀ j, (∑ i, if inPair i j then 1 else 0 : ℕ) = 2 := by
    unfold inPair
    decide +kernel
  have total := sum_le_sum (s := univ) (fun i _ => cap i)
  simp only [card_filter, sum_add_distrib] at total
  rw [sum_comm] at total
  simp [twice] at total
  omega

/-- The position preceding a least singleton can take one fewer vertex,
since adjoining that singleton still gives an old clique. -/
private theorem redSix (G : CliqueGraph n s k) (hs : 2 ≤ s) (S : Finset (V 6 n))
    (size : S.card = 3 * s - 3) (h : RedClique (pattern k) G S) : False := by
  obtain ⟨Q,r,sz,cl,inj,extend⟩ := decompose _ G S h
  have cap (A) (sub : A ⊆ Q) (a : Old G A) : A.card + r < s := by
    obtain ⟨B,_,_,b,bc⟩ := extend _ sub a
    exact bc ▸ oldSize b
  let T := fun i => Q.filter (fun y => pos y.1 = i)
  have sub (i) : T i ⊆ Q := filter_subset _ _
  have old (i) : Old G (T i) := by
    apply oldOn cl inj (sub i)
    intro x hx y hy
    apply Bool.eq_false_iff.mpr
    intro arc
    have eq := nextPos k _ _ arc
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at eq
    exact (show ∀ j : Fin 3, j ≠ j + 1 by decide +kernel) i eq
  have bound (i) : (T i).card + r ≤ s - 1 := Nat.le_sub_one_of_lt (cap _ (sub i) (old i))
  by_cases empty : Q.card = 0
  · have := bound 0
    omega
  obtain ⟨x,hx,least⟩ := exists_min_image Q Prod.snd (card_pos.mp (by omega))
  let j := pos x.1 + 2
  have out : x ∉ T j := fun hmem =>
    (show ∀ i : Fin 3, i ≠ i + 2 by decide +kernel) _ (mem_filter.mp hmem).2
  have larger : Old G (insert x (T j)) := by
    apply insertOld (old j)
    intro y hy
    have d : x ≠ y := fun e => out (e.symm ▸ hy)
    have lt : x.2 < y.2 := lt_of_le_of_ne (least y (sub j hy)) (fun e => d (inj hx (sub j hy) e))
    have miss : (pattern k).arc x.1 y.1 = false := by
      apply Bool.eq_false_iff.mpr
      intro arc
      have eq := (nextPos k _ _ arc).symm.trans (mem_filter.mp hy).2
      exact (show ∀ i : Fin 3, i + 1 ≠ i + 2 by decide +kernel) _ eq
    simpa [merged,edge,lt,miss] using cl x hx y (sub j hy) d
  have extra := cap _ (insert_subset hx (sub j)) larger
  rw [card_insert_of_notMem out] at extra
  have count : Q.card = ∑ i, (T i).card :=
    card_eq_sum_card_fiberwise (f := fun x : V 6 n => pos x.1) (fun _ _ => mem_univ _)
  have total : ∑ i, ((T i).card + r) < ∑ _ : Fin 3, (s - 1) :=
    sum_lt_sum (fun i _ => bound i) ⟨j,mem_univ _,by omega⟩
  rw [sum_add_distrib,← count] at total
  simp at total
  omega

private def lift (P : Pattern l) (G : CliqueGraph n s k)
    (red : ∀ S : Finset (V l n), S.card = m → RedClique P G S → False)
    (blue : ∀ T : Finset (V l n), (T.image Prod.snd).card < k → Copies.Avoids P T → T.card < k + 3) :
    CliqueGraph (l * n) m (k + 3) :=
  let f : Fin (l * n) ↪ V l n := finProdFinEquiv.symm.toEmbedding
  { red := fun x y => merged P G (f x) (f y)
    loopless := fun x => by simp [merged,edge,P.diag,G.loopless]
    symm := fun x y => by unfold merged; rw [G.symm,Copies.flip]
    noRed := Copies.pull f (fun x y => merged P G x y = true) red
    noBlue := Copies.pull f (fun x y => merged P G x y = false) (Copies.blue P G blue) }

end CopyLift

open CopyLift

def r_five_copy_all_s (n s k : ℕ) (hs : 2 ≤ s) :
    CliqueGraph n s k → CliqueGraph (5 * n) (5 * (s - 1) / 2 + 1) (k + 3) :=
  fun G => lift five G (redFive G hs) Copies.fiveBound

def r_six_copy_all_s (n s k : ℕ) (hs : 2 ≤ s) :
    CliqueGraph n s k → CliqueGraph (6 * n) (3 * s - 3) (k + 3) :=
  fun G => lift (pattern k) G (redSix G hs) blueSix

def r_11_k_add_3_five_copy (n k : ℕ) :
    CliqueGraph n 5 k → CliqueGraph (5 * n) 11 (k + 3) :=
  r_five_copy_all_s n 5 k (by decide +kernel)

def r_12_k_add_3_six_copy (n k : ℕ) :
    CliqueGraph n 5 k → CliqueGraph (6 * n) 12 (k + 3) :=
  r_six_copy_all_s n 5 k (by decide +kernel)

/-- The last color is blue. The other colors have the clique bounds in
`cs`, in order. Exactly the diagonal is uncolored. -/
structure MultiColorGraph (N : ℕ) (cs : List ℕ) (k : ℕ) where
  col : Fin N → Fin N → Option (Fin (cs.length + 1))
  loopless : ∀ x y, col x y = none ↔ x = y
  symm : ∀ x y, col x y = col y x
  noMono : ∀ i : Fin (cs.length + 1), ∀ S : Finset (Fin N),
    S.card = cs[i.val]?.getD k → ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = some i)

variable {cs : List ℕ} {a b : ℕ}

namespace CopyLift

private def ofColoring (f : Fin n → Fin n → Fin (cs.length + 1))
    (sym : ∀ x y, f x y = f y x)
    (avoid : ∀ i : Fin (cs.length + 1), ∀ S : Finset (Fin n),
      S.card = cs[i.val]?.getD k → ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y = i)) :
    MultiColorGraph n cs k where
  col x y := if x = y then none else some (f x y)
  loopless := by simp
  symm x y := by simp only [sym x y, eq_comm (a := x) (b := y)]
  noMono i S size mono := avoid i S size fun x hx y hy d => by
    simpa [d] using mono x hx y hy d

variable (G : MultiColorGraph n cs k)

/-- Give the diagonal the blue value when projecting copies onto base labels. -/
private def shade (x y : Fin n) : Fin (cs.length + 1) :=
  (G.col x y).getD (Fin.last _)

private theorem shadeSymm (x y : Fin n) : shade G x y = shade G y x := by
  unfold shade
  rw [G.symm]

private theorem shadeDiag (x : Fin n) : shade G x x = Fin.last cs.length := by
  simp [shade,(G.loopless x x).mpr rfl]

private theorem shadeBound (i : Fin (cs.length + 1)) (S : Finset (Fin n))
    (size : S.card = cs[i.val]?.getD k)
    (mono : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → shade G x y = i) : False := by
  apply G.noMono i S size
  intro x hx y hy d
  rw [← mono x hx y hy d]
  unfold shade
  cases h : G.col x y with
  | none => exact (d ((G.loopless x y).mp h)).elim
  | some _ => rfl

/-- Coarsen all the nonblue colors for the blue clique bound. -/
private def binary : CliqueGraph n (n + 1) k where
  red x y := decide (shade G x y ≠ Fin.last _)
  loopless x := by simp [shadeDiag]
  symm x y := by rw [shadeSymm]
  noRed S size := by
    have le : S.card ≤ n := by simpa using card_le_univ S
    omega
  noBlue S size mono := by
    apply shadeBound G (Fin.last cs.length) S (by simpa using size)
    intro x hx y hy d
    simpa using mono x hx y hy d

/-- The pattern takes color zero. All remaining edges inherit their
base color with its index shifted by one. -/
private def paint (x y : V 6 n) : Fin ((3 :: cs).length + 1) :=
  if edge (pattern k) x y then 0 else (shade G x.2 y.2).succ

private theorem paintBound (i : Fin ((3 :: cs).length + 1)) :
    ∀ S : Finset (V 6 n), S.card = (3 :: cs)[i.val]?.getD (k + 3) →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → paint G x y = i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · intro S size mono
    have arcs (x) (hx : x ∈ S) (y) (hy : y ∈ S) (d : x ≠ y) : edge (pattern k) x y := by
      have e := mono x hx y hy d
      unfold paint at e
      split at e
      · assumption
      exact (Fin.succ_ne_zero _ e).elim
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp (show S.card = 3 from size)
    exact Copies.noTriangle _ x y z (arcs x (by simp) y (by simp) xy)
      (arcs x (by simp) z (by simp) xz) (arcs y (by simp) z (by simp) yz)
  intro S size mono
  have inherited (x) (hx : x ∈ S) (y) (hy : y ∈ S) (d : x ≠ y) :
      edge (pattern k) x y = false ∧ shade G x.2 y.2 = j := by
    have e := mono x hx y hy d
    unfold paint at e
    split at e
    · exact (Fin.succ_ne_zero j e.symm).elim
    exact ⟨Bool.eq_false_iff.mpr (by assumption),Fin.succ_inj.mp e⟩
  by_cases blue : j = Fin.last cs.length
  · subst j
    apply Copies.blue (pattern k) (binary G) blueSix S (by simpa using size)
    intro x hx y hy d
    obtain ⟨miss,col⟩ := inherited x hx y hy d
    simp [binary,miss,col]
  have lt : j.val < cs.length := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
    (fun e => blue (Fin.ext e))
  have inj : Set.InjOn Prod.snd (S : Set (V 6 n)) := by
    intro x hx y hy e
    by_contra d
    have col := (inherited x hx y hy d).2
    rw [show x.2 = y.2 from e,shadeDiag] at col
    exact blue col.symm
  apply shadeBound G j (S.image Prod.snd)
  · rw [card_image_iff.mpr inj]
    simpa [List.getElem?_eq_getElem lt] using size
  intro x hx y hy d
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact (inherited u hu v hv (fun e => d (congrArg Prod.snd e))).2

end CopyLift

def CliqueGraph.toMultiColor (G : CliqueGraph n s k) : MultiColorGraph n [s] k := by
  refine ofColoring (fun x y => if G.red x y then 0 else 1) (fun x y => by rw [G.symm]) ?_
  intro i S size mono
  fin_cases i
  · apply G.noRed S size
    intro x hx y hy d
    simpa using mono x hx y hy d
  apply G.noBlue S size
  intro x hx y hy d
  simpa using mono x hx y hy d

def Color3Graph.toMultiColor (G : Color3Graph n a b k) : MultiColorGraph n [a, b] k :=
  ofColoring G.col G.symm fun i S size => G.noMono i S (by fin_cases i <;> exact size)

def multicolor_six_copy_step (G : MultiColorGraph n cs k) :
    MultiColorGraph (6 * n) (3 :: cs) (k + 3) :=
  let f : Fin (6 * n) ↪ V 6 n := finProdFinEquiv.symm.toEmbedding
  ofColoring (fun x y => paint G (f x) (f y))
    (fun x y => by unfold paint; rw [Copies.flip,shadeSymm])
    (fun i => Copies.pull f (fun x y => paint G x y = i) (paintBound G i))

def multicolor_six_copy_iter (r : ℕ) :
    MultiColorGraph n cs k → MultiColorGraph (6 ^ r * n) (List.replicate r 3 ++ cs) (k + 3 * r) := by
  induction r with
  | zero => simpa using (id : MultiColorGraph n cs k → MultiColorGraph n cs k)
  | succ r ih =>
    rw [pow_succ',mul_assoc,List.replicate_succ,List.cons_append,Nat.mul_succ,← Nat.add_assoc]
    exact fun G => multicolor_six_copy_step (ih G)

def r_3_s_k_add_3_six_copy (n s k : ℕ) (G : CliqueGraph n s k) :
    Color3Graph (6 * n) 3 s (k + 3) :=
  let H := multicolor_six_copy_step G.toMultiColor
  { col := shade H
    symm := shadeSymm H
    noMono := fun i S size => shadeBound H i S (by fin_cases i <;> exact size) }

theorem r_11_26_ge_3301 : Nonempty (CliqueGraph 3300 11 26) :=
  r_5_23_ge_661.map (r_11_k_add_3_five_copy 660 23)

theorem r_12_26_ge_3961 : Nonempty (CliqueGraph 3960 12 26) :=
  r_5_23_ge_661.map (r_12_k_add_3_six_copy 660 23)

theorem r_3_5_26_ge_3961 : Nonempty (Color3Graph 3960 3 5 26) :=
  r_5_23_ge_661.map (r_3_s_k_add_3_six_copy 660 5 23)

theorem r_16_25_ge_6301 : Nonempty (CliqueGraph 6300 16 25) :=
  r_7_22_ge_1261.map (r_five_copy_all_s 1260 7 22 (by decide +kernel))

theorem r_18_25_ge_7561 : Nonempty (CliqueGraph 7560 18 25) :=
  r_7_22_ge_1261.map (r_six_copy_all_s 1260 7 22 (by decide +kernel))

theorem r_3_7_25_ge_7561 : Nonempty (Color3Graph 7560 3 7 25) :=
  r_7_22_ge_1261.map (r_3_s_k_add_3_six_copy 1260 7 22)

theorem r_3_3_3_26_ge_3961 : Nonempty (MultiColorGraph 3960 [3, 3, 3] 26) :=
  r_3_3_23_ge_661.map fun G => multicolor_six_copy_step G.toMultiColor

private def swapFirst (G : Color3Graph n a b k) : Color3Graph n b a k :=
  let p := Equiv.swap (0 : Fin 3) 1
  { col := fun x y => p (G.col x y)
    symm := fun x y => congrArg p (G.symm x y)
    noMono := by
      intro i S size mono
      apply G.noMono (p i) S (by fin_cases i <;> exact size)
      intro x hx y hy d
      rw [← mono x hx y hy d]
      exact (Equiv.swap_apply_self _ _ _).symm }

theorem r_3_3_4_25_ge_9073 : Nonempty (MultiColorGraph 9072 [3, 3, 4] 25) :=
  r_3_4_22_ge_1513.map fun G => multicolor_six_copy_step (swapFirst G).toMultiColor
