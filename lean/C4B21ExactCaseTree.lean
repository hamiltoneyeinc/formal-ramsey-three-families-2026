import C4FRS7LowerWindowStructure

/-! A two-layer enumeration for quadrilaterals versus the book with 21 pages. -/

open Finset

def C4BookGraph.relabel {N n : ℕ} (G : C4BookGraph N n) (σ : Equiv.Perm (Fin N)) :
    C4BookGraph N n where
  red x := (G.red (σ x)).map σ.symm.toEmbedding
  loopless x := by simp [mem_map_equiv, G.loopless]
  symm := by
    intro x y
    simp only [mem_map_equiv, Equiv.symm_symm]
    exact G.symm
  c4 := by
    intro x y h
    rw [← map_inter, card_map]
    exact G.c4 (σ.injective.ne h)
  pages := by
    intro x y h hn
    simp only [mem_map_equiv, Equiv.symm_symm] at hn
    have e : (univ.filter fun z => z ≠ x ∧ z ≠ y ∧
        z ∉ (G.red (σ x)).map σ.symm.toEmbedding ∧ z ∉ (G.red (σ y)).map σ.symm.toEmbedding) =
        (univ.filter fun z => z ≠ σ x ∧ z ≠ σ y ∧ z ∉ G.red (σ x) ∧ z ∉ G.red (σ y)).map
          σ.symm.toEmbedding := by
      ext z
      simp [mem_map_equiv]
    rw [e, card_map]
    exact G.pages (σ.injective.ne h) hn

namespace B21

abbrev V := Fin 32
abbrev Graph := C4BookGraph 32 21
abbrev Row := List V
abbrev Blocks := V → Row

variable (G : Graph)

def block (r i : V) := G.red i \ insert r (G.red r)
def layer (r : V) := (G.red r).biUnion (block G r)
def rest (r : V) := (univ \ insert r (G.red r)) \ layer G r
def Lists (S : Finset V) (l : Row) := l.Nodup ∧ l.toFinset = S

def Independent (l : Row) := ∀ x ∈ l, ∀ y ∈ l, ¬G.adj x y

/-- An induced matching in order, followed by isolated vertices. -/
def Pairs : ℕ → Row → Prop
  | 0, l => Independent G l
  | n+1, l => ∃ a b t, l = a :: b :: t ∧ G.adj a b ∧
      (∀ x ∈ t, ¬G.adj a x ∧ ¬G.adj b x) ∧ Pairs n t

def RowEdges (skip : Bool) (m : ℕ) (l : Row) : Prop :=
  if skip then ∃ a t, l = a :: t ∧ (∀ x ∈ t, ¬G.adj a x) ∧ Pairs G m t
  else Pairs G m l

def Degrees (k : ℕ) (l : Row) : Prop :=
  (∀ x ∈ l.take k, G.deg x = 5) ∧ (∀ x ∈ l.drop k, G.deg x = 6) ∧ k ≤ l.length

def BlockSB (R B : Row) : Prop :=
  ∀ j : ℕ, j < 3 → ∀ u, R[j]? = some u → ∀ x ∈ B.drop (j+1), ¬G.adj u x

def ForbidK1InRem (R : Row) : Prop :=
  ∀ u ∈ R, G.deg u = 5 → ∃ v ∈ R, G.deg v = 5 ∧ G.adj u v

/-- The order is root, first neighborhood, consecutive blocks in the same order,
then the remainder. The first k neighbors are low. With skip, the first is isolated. -/
def BFSLayout (k : ℕ) (skip : Bool) (m : ℕ) (r : V) (l : Row) (b : Blocks) (R : Row) : Prop :=
  G.deg r = 5 ∧ Lists (G.red r) l ∧ Degrees G k l ∧ RowEdges G skip m l ∧
  (∀ i ∈ l, Lists (block G r i) (b i) ∧
    (b i).length = G.deg i - 1 - (G.red i ∩ G.red r).card ∧ ∀ x ∈ b i, G.deg x = 6) ∧
  Lists (rest G r) R ∧
  (∀ i ∈ l, ∀ j ∈ l, G.adj i j → ∀ x ∈ b i, ∀ y ∈ b j, ¬G.adj x y) ∧
  (∀ w ∈ l.flatMap b ++ R, ∀ i ∈ l, (G.red w ∩ (b i).toFinset).card ≤ 1) ∧
  (∀ u, G.deg u = 5 ∨ G.deg u = 6) ∧
  (∀ u ∈ G.low 5, ∀ v ∈ G.low 5, u ≠ v → ¬G.adj u v → (G.red u ∩ G.red v).card = 0)

def LowSeparation (l : Row) (b : Blocks) (R : Row) : Prop :=
  ∀ i ∈ l, G.deg i = 5 → ∀ x ∈ b i, ∀ u ∈ R, G.deg u = 5 → ¬G.adj x u

abbrev Extra := Graph → Row → Blocks → Row → Prop

def firstRow : Row := [1,2,3,4,5]

/-- All predicates refer to the numbered graph. The length equations fix the
cut points uniquely in the ordered list of labels 6 through 31. -/
def Leaf (k : ℕ) (skip : Bool) (m : ℕ) (P : Extra) : Prop :=
  ∃ (b : Blocks) (R : Row), (List.finRange 32).drop 6 = firstRow.flatMap b ++ R ∧
    BFSLayout G k skip m 0 firstRow b R ∧ P G firstRow b R

def ordinary (k : ℕ) (l : Row) (b : Blocks) (R : Row) : Prop :=
  (∃ n, Degrees G n R ∧ (k = 0 → 0 < n)) ∧
  (k = 1 → ForbidK1InRem G R) ∧ ∀ i ∈ l, BlockSB G R (b i)

def triangle (s : Row) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.adj x y

def lastPhase (l : Row) (b : Blocks) (R : Row) : Prop :=
  Degrees G 3 R ∧ triangle G (R.take 3) ∧ LowSeparation G l b R ∧
  ∀ i ∈ l, BlockSB G R (b i)

def firstBlock (iso : Bool) (R B : Row) : Prop :=
  if iso then Pairs G 2 B ∧
    (∀ u, R[0]? = some u → ∀ x ∈ B.drop 1, ¬G.adj u x) ∧
    (∀ u, R[1]? = some u → ∀ x ∈ B.drop 3, ¬G.adj u x)
  else Pairs G 1 B

def thirdPhase (iso : Bool) (n : ℕ) (l : Row) (b : Blocks) (R : Row) : Prop :=
  Degrees G (2*n) R ∧ Pairs G n (R.take (2*n)) ∧ LowSeparation G l b R ∧
  ∃ i t, l = i :: t ∧ firstBlock G iso R (b i) ∧ ∀ j ∈ t, BlockSB G R (b j)

def special (edge : Bool) (l : Row) (b : Blocks) (R : Row) : Prop :=
  ∃ (z : V) (s : V → V), R = [z] ∧ G.deg z = 5 ∧ G.red z = (l.map s).toFinset ∧
    (∀ i ∈ l, ∃ t, b i = s i :: t ∧ (∀ x ∈ t, ¬G.adj (s i) x) ∧ Pairs G 2 t) ∧
    ∃ i j t a c d e f g h p, l = i :: j :: t ∧
      b i = [s i,a,c,d,e] ∧ b j = [s j,f,g,h,p] ∧
      if edge then G.adj (s i) (s j) ∧ G.adj a f ∧ G.adj c h ∧ G.adj d g ∧ G.adj e p
      else Independent G (l.map s) ∧ G.adj (s i) f ∧ G.adj a (s j)

end B21

open B21

def Satisfies_P1_K1_m0_A (G : Graph) := Leaf G 0 false 0 (fun H => special H true)
def Satisfies_P1_K1_m0_B (G : Graph) := Leaf G 0 false 0 (fun H => special H false)
def Satisfies_P1_K1_m1 (G : Graph) := Leaf G 0 false 1 (fun H => ordinary H 0)
def Satisfies_P1_K1_m2 (G : Graph) := Leaf G 0 false 2 (fun H => ordinary H 0)
def Satisfies_P2_K2_iso_m0 (G : Graph) := Leaf G 1 true 0 (fun H => ordinary H 1)
def Satisfies_P2_K2_iso_m1 (G : Graph) := Leaf G 1 true 1 (fun H => ordinary H 1)
def Satisfies_P2_K2_e12_m0 (G : Graph) := Leaf G 1 false 1 (fun H => ordinary H 1)
def Satisfies_P3_K2_iso_m2_L2 (G : Graph) := Leaf G 1 true 2 (fun H => thirdPhase H true 0)
def Satisfies_P3_K2_iso_m2_L4 (G : Graph) := Leaf G 1 true 2 (fun H => thirdPhase H true 1)
def Satisfies_P3_K2_iso_m2_L6 (G : Graph) := Leaf G 1 true 2 (fun H => thirdPhase H true 2)
def Satisfies_P3_K2_e12_m1_L2 (G : Graph) := Leaf G 1 false 2 (fun H => thirdPhase H false 0)
def Satisfies_P3_K2_e12_m1_L4 (G : Graph) := Leaf G 1 false 2 (fun H => thirdPhase H false 1)
def Satisfies_P3_K2_e12_m1_L6 (G : Graph) := Leaf G 1 false 2 (fun H => thirdPhase H false 2)
def Satisfies_P4_K3_e12_m0_L6 (G : Graph) := Leaf G 2 false 1 lastPhase
def Satisfies_P4_K3_e12_m1_L6 (G : Graph) := Leaf G 2 false 2 lastPhase

def Excluded (P : Graph → Prop) := ¬ ∃ G, P G

def Phase1 := Excluded Satisfies_P1_K1_m0_A ∧ Excluded Satisfies_P1_K1_m0_B ∧
  Excluded Satisfies_P1_K1_m1 ∧ Excluded Satisfies_P1_K1_m2
def Phase2 := Excluded Satisfies_P2_K2_iso_m0 ∧ Excluded Satisfies_P2_K2_iso_m1 ∧
  Excluded Satisfies_P2_K2_e12_m0
def Phase3 := Excluded Satisfies_P3_K2_iso_m2_L2 ∧ Excluded Satisfies_P3_K2_iso_m2_L4 ∧
  Excluded Satisfies_P3_K2_iso_m2_L6 ∧ Excluded Satisfies_P3_K2_e12_m1_L2 ∧
  Excluded Satisfies_P3_K2_e12_m1_L4 ∧ Excluded Satisfies_P3_K2_e12_m1_L6
def Phase4 := Excluded Satisfies_P4_K3_e12_m0_L6 ∧ Excluded Satisfies_P4_K3_e12_m1_L6

namespace B21

variable {G : Graph} {r i j x y z : V} {l t R : Row} {S T : Finset V}

private theorem Lists.mem (h : Lists S l) : x ∈ l ↔ x ∈ S := by
  rw [← h.2, List.mem_toFinset]

private theorem Lists.len (h : Lists S l) : l.length = S.card := by
  rw [← h.2, List.toFinset_card_of_nodup h.1]

private theorem listing (S : Finset V) : Lists S S.toList := ⟨S.nodup_toList, S.toList_toFinset⟩

private theorem Lists.push (h : Lists (S.erase x) l) (hx : x ∈ S) : Lists S (x :: l) :=
  ⟨List.nodup_cons.mpr ⟨fun e => (mem_erase.mp (h.mem.mp e)).1 rfl, h.1⟩,
    by rw [List.toFinset_cons, h.2, insert_erase hx]⟩

private theorem lowSizes (G : Graph) :
    2 ≤ (G.low 5).card ∧ Even (G.low 5).card ∧ (G.low 5).card ≤ 6 :=
  ⟨(c4_b21_n32_exact_reduction G).2.1, (c4_b21_n32_exact_reduction G).2.2.1,
    c4_frs7_n2_low_card_le_of_odd 5 (by decide) G (by decide)⟩

private theorem unique (hne : x ≠ y) (a : G.adj x i) (b : G.adj y i)
    (c : G.adj x j) (d : G.adj y j) : i = j :=
  card_le_one.mp (G.c4 hne) _ (mem_inter.mpr ⟨a,b⟩) _ (mem_inter.mpr ⟨c,d⟩)

private theorem distinct (h : G.adj x y) : x ≠ y := by
  rintro rfl
  exact G.loopless _ h

private theorem lowLink (hx : x ∈ G.low 5) (hy : y ∈ G.low 5) (ne : x ≠ y)
    (a : G.adj x z) (b : G.adj y z) : G.adj x y :=
  G.low_adjacent (by decide) hx hy ne a b

private theorem outside (hx : x ∈ block G r i) : x ≠ r ∧ x ∉ G.red r :=
  not_or.mp (mt mem_insert.mpr (mem_sdiff.mp hx).2)

private theorem remote (hx : x ∈ rest G r) :
    x ≠ r ∧ x ∉ G.red r ∧ ∀ i ∈ G.red r, ¬G.adj i x := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨c,d⟩ := not_or.mp (mt mem_insert.mpr (mem_sdiff.mp a).2)
  exact ⟨c,d,fun i hi e => b (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨e,(mem_sdiff.mp a).2⟩⟩)⟩

private theorem highBlock (hr : r ∈ G.low 5) (hi : i ∈ G.red r)
    (hx : x ∈ block G r i) : G.deg x = 6 :=
  ((c4_b21_n32_exact_reduction G).1 x).resolve_left fun h =>
    (outside hx).2 (lowLink hr (G.mem_low.mpr h) (outside hx).1.symm hi
      (G.symm.mp (mem_sdiff.mp hx).1))

private theorem apart (G : Graph) (r : V) :
    (↑(G.red r) : Set V).PairwiseDisjoint (block G r) := by
  intro i hi j hj ne
  exact disjoint_left.mpr fun x hx hy =>
    (outside hx).1 (unique ne (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      (G.symm.mp hi) (G.symm.mp hj))

private theorem layerSub (G : Graph) (r : V) :
    layer G r ⊆ univ \ insert r (G.red r) :=
  biUnion_subset.mpr fun _ _ _ hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩

private theorem partition (G : Graph) (r : V) :
    (rest G r).card + (layer G r).card + ((G.red r).card + 1) = 32 := by
  rw [rest, card_sdiff_add_card_eq_card (layerSub G r), ← card_insert_of_notMem (G.loopless r),
    card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

private theorem lowRest (hr : r ∈ G.low 5) (hx : x ∈ G.low 5)
    (ne : x ≠ r) (hn : x ∉ G.red r) : x ∈ rest G r := by
  refine mem_sdiff.mpr ⟨by simp [ne, hn], fun e => ?_⟩
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp e
  have := highBlock hr hi h
  have : G.deg x = 5 := G.mem_low.mp hx
  omega

private theorem lowPartition (hr : r ∈ G.low 5) :
    (rest G r ∩ G.low 5).card + ((G.red r ∩ G.low 5).card + 1) = (G.low 5).card := by
  have e : rest G r ∩ G.low 5 = G.low 5 \ insert r (G.red r ∩ G.low 5) := by
    ext x
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨b, by simp [(remote a).1, (remote a).2.1]⟩
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      simp only [mem_insert, mem_inter, a, and_true, not_or] at b
      exact mem_inter.mpr ⟨lowRest hr a b.1 b.2,a⟩
  rw [e, ← card_insert_of_notMem (show r ∉ G.red r ∩ G.low 5 by simp [G.loopless]),
    card_sdiff_add_card_eq_card (insert_subset hr inter_subset_right)]

private theorem lowClosed (hr : r ∈ G.low 5) (hx : x ∈ rest G r ∩ G.low 5) :
    G.red x ∩ G.low 5 ⊆ rest G r ∩ G.low 5 := by
  obtain ⟨a,b⟩ := mem_inter.mp hx
  intro y hy
  obtain ⟨u,v⟩ := mem_inter.mp hy
  exact mem_inter.mpr ⟨lowRest hr v (by rintro rfl; exact (remote a).2.1 (G.symm.mp u))
    (fun h => (remote a).2.1 (lowLink hr b (remote a).1.symm h u)),v⟩

private theorem separate {b : Blocks} (hl : Lists (G.red r) l)
    (hb : ∀ i ∈ l, Lists (block G r i) (b i)) (hR : Lists (rest G r) R) :
    LowSeparation G l b R := by
  intro i hi di x hx u hu du e
  have h := remote (hR.mem.mp hu)
  exact h.2.2 i (hl.mem.mp hi) (lowLink (G.mem_low.mpr di) (G.mem_low.mpr du)
    (by rintro rfl; exact h.2.1 (hl.mem.mp hi))
    (mem_sdiff.mp ((hb i hi).mem.mp hx)).1 (G.symm.mp e))

private theorem numbering (w : Row) (hw : w.length = 32) (hall : ∀ x, x ∈ w) :
    ∃ σ : Equiv.Perm V, (List.finRange 32).map σ = w := by
  let f : V → V := fun i => w.get (Fin.cast hw.symm i)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := List.get_of_mem (hall x)
    exact ⟨Fin.cast hw i,hi⟩
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩, ?_⟩
  change (List.finRange 32).map f = w
  rw [← List.ofFn_eq_map]
  apply List.ext_getElem
  · rw [List.length_ofFn, hw]
  · intro n hn hn'
    rw [List.getElem_ofFn]
    rfl

private theorem layout {k m : ℕ} {skip : Bool} {b : Blocks}
    (hr : r ∈ G.low 5) (hl : Lists (G.red r) l) (hd : Degrees G k l)
    (he : RowEdges G skip m l) (hb : ∀ i ∈ l, Lists (block G r i) (b i))
    (hR : Lists (rest G r) R) : BFSLayout G k skip m r l b R := by
  have d := c4_b21_n32_exact_reduction G
  refine ⟨G.mem_low.mp hr,hl,hd,he,fun i hi => ⟨hb i hi,?_,fun x hx =>
    highBlock hr (hl.mem.mp hi) ((hb i hi).mem.mp hx)⟩,hR,?_,?_,d.1,d.2.2.2.2.1⟩
  · have eq := card_sdiff_add_card_inter (G.red i) (insert r (G.red r))
    rw [inter_insert_of_mem (G.symm.mp (hl.mem.mp hi)),
      card_insert_of_notMem (by simp [G.loopless])] at eq
    rw [(hb i hi).len,block,C4BookGraph.deg]
    omega
  · intro i hi j hj hij x hx y hy e
    have a := (hb i hi).mem.mp hx
    have c := (hb j hj).mem.mp hy
    exact (outside a).2 (unique (show i ≠ y by
      rintro rfl
      exact (outside c).2 (hl.mem.mp hi)) (mem_sdiff.mp a).1 (G.symm.mp e)
        hij (G.symm.mp (mem_sdiff.mp c).1) ▸ hl.mem.mp hj)
  · intro w hw i hi
    have hn : w ∉ G.red r := by
      rcases List.mem_append.mp hw with a | a
      · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp a
        exact (outside ((hb j hj).mem.mp h)).2
      exact (remote (hR.mem.mp a)).2.1
    rw [(hb i hi).2]
    exact (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
      (G.c4 (show w ≠ i by rintro rfl; exact hn (hl.mem.mp hi)))

private def move (σ : Equiv.Perm V) (b : Blocks) : Blocks :=
  fun i => (b (σ.symm i)).map σ

private def Invariant (P : Extra) : Prop :=
  ∀ {H : Graph} {a : Row} {b : Blocks} {t : Row}, P H a b t →
    ∀ σ : Equiv.Perm V, P (H.relabel σ.symm) (a.map σ) (move σ b) (t.map σ)

section

variable (σ : Equiv.Perm V)

private theorem redMap (G : Graph) (x : V) :
    (G.relabel σ.symm).red (σ x) = (G.red x).map σ.toEmbedding := by
  simp [C4BookGraph.relabel]

private theorem adjMap (G : Graph) (x y : V) :
    (G.relabel σ.symm).adj (σ x) (σ y) ↔ G.adj x y := by
  simp [C4BookGraph.adj,redMap]

private theorem degMap (G : Graph) (x : V) : (G.relabel σ.symm).deg (σ x) = G.deg x := by
  rw [C4BookGraph.deg,redMap,card_map]

private theorem setMap (l : Row) : (l.map σ).toFinset = l.toFinset.map σ.toEmbedding := by
  ext w
  simp [List.mem_map,mem_map_equiv,← Equiv.eq_symm_apply]

private theorem listsMap (h : Lists S l) : Lists (S.map σ.toEmbedding) (l.map σ) :=
  ⟨h.1.map σ.injective,by rw [setMap,h.2]⟩

private theorem degreesMap {k : ℕ} (h : Degrees G k l) : Degrees (G.relabel σ.symm) k (l.map σ) := by
  simpa only [Degrees,← List.map_take,← List.map_drop,List.forall_mem_map,degMap,List.length_map]
    using h

private theorem pairsMap {m : ℕ} (h : Pairs G m l) : Pairs (G.relabel σ.symm) m (l.map σ) := by
  induction m generalizing l with
  | zero => simpa only [Pairs,Independent,List.forall_mem_map,adjMap] using h
  | succ m ih =>
    obtain ⟨a,b,t,rfl,e,n,p⟩ := h
    exact ⟨σ a,σ b,t.map σ,rfl,(adjMap σ G a b).mpr e,by
      simpa only [List.forall_mem_map,adjMap] using n,ih p⟩

private theorem rowMap {skip : Bool} {m : ℕ} (h : RowEdges G skip m l) :
    RowEdges (G.relabel σ.symm) skip m (l.map σ) := by
  cases skip
  · exact pairsMap σ h
  obtain ⟨a,t,rfl,n,p⟩ := h
  exact ⟨σ a,t.map σ,rfl,by simpa only [List.forall_mem_map,adjMap] using n,pairsMap σ p⟩

private theorem blockMap (G : Graph) (r i : V) :
    block (G.relabel σ.symm) (σ r) (σ i) = (block G r i).map σ.toEmbedding := by
  simp only [block,redMap,Finset.map_sdiff,map_insert,Equiv.toEmbedding_apply]

private theorem restMap (G : Graph) (r : V) :
    rest (G.relabel σ.symm) (σ r) = (rest G r).map σ.toEmbedding := by
  have lay : layer (G.relabel σ.symm) (σ r) = (layer G r).map σ.toEmbedding := by
    ext x
    obtain ⟨x,rfl⟩ := σ.surjective x
    simp only [layer,redMap,mem_biUnion,mem_map_equiv,Equiv.symm_apply_apply]
    rw [← σ.exists_congr_right]
    simp only [Equiv.symm_apply_apply,blockMap,mem_map_equiv]
  simp only [rest,lay,redMap,Finset.map_sdiff,map_univ_equiv,map_insert,Equiv.toEmbedding_apply]

private theorem restrictionMap {a d : ℕ} (h : ∀ u, R[a]? = some u →
    ∀ x ∈ l.drop d, ¬G.adj u x) :
    ∀ u, (R.map σ)[a]? = some u → ∀ x ∈ (l.map σ).drop d, ¬(G.relabel σ.symm).adj u x := by
  intro u hu
  rw [List.getElem?_map,Option.map_eq_some_iff] at hu
  obtain ⟨w,hw,rfl⟩ := hu
  simpa only [← List.map_drop,List.forall_mem_map,adjMap] using h w hw

private theorem sbMap (h : BlockSB G R l) : BlockSB (G.relabel σ.symm) (R.map σ) (l.map σ) :=
  fun j hj => restrictionMap σ (h j hj)

private theorem moved (b : Blocks) (i : V) : move σ b (σ i) = (b i).map σ := by simp [move]

private theorem sbAllMap {b : Blocks} (h : ∀ i ∈ l, BlockSB G R (b i)) :
    ∀ i ∈ l.map σ, BlockSB (G.relabel σ.symm) (R.map σ) (move σ b i) := by
  simp only [List.forall_mem_map,moved]
  exact fun i hi => sbMap σ (h i hi)

private theorem sepMap {b : Blocks} (h : LowSeparation G l b R) :
    LowSeparation (G.relabel σ.symm) (l.map σ) (move σ b) (R.map σ) := by
  simpa only [LowSeparation,List.forall_mem_map,moved,degMap,adjMap] using h

end

private theorem ordinaryInv (k : ℕ) : Invariant (fun H => ordinary H k) := by
  rintro H a b t ⟨⟨n,d,p⟩,f,s⟩ σ
  refine ⟨⟨n,degreesMap σ d,p⟩,?_,sbAllMap σ s⟩
  intro e
  rw [ForbidK1InRem,List.forall_mem_map]
  intro u hu du
  rw [degMap] at du
  obtain ⟨v,hv,dv,ev⟩ := f e u hu du
  exact ⟨σ v,List.mem_map_of_mem hv,(degMap σ H v).trans dv,(adjMap σ H u v).mpr ev⟩

private theorem lastInv : Invariant lastPhase := by
  rintro H a b t ⟨d,h,q,s⟩ σ
  refine ⟨degreesMap σ d,?_,sepMap σ q,sbAllMap σ s⟩
  simpa only [triangle,← List.map_take,List.forall_mem_map,ne_eq,Equiv.apply_eq_iff_eq,adjMap] using h

private theorem thirdInv (iso : Bool) (n : ℕ) : Invariant (fun H => thirdPhase H iso n) := by
  rintro H a b t ⟨d,p,q,i,l,rfl,f,s⟩ σ
  refine ⟨degreesMap σ d,by rw [← List.map_take]; exact pairsMap σ p,sepMap σ q,
    σ i,l.map σ,rfl,?_,sbAllMap σ s⟩
  rw [moved]
  cases iso
  · exact pairsMap σ f
  exact ⟨pairsMap σ f.1,restrictionMap σ f.2.1,restrictionMap σ f.2.2⟩

private theorem specialInv (edge : Bool) : Invariant (fun H => special H edge) := by
  rintro H a b t ⟨z,s,rfl,d,h,bs,i,j,l,u,v,w,x,y,k,p,q,ha,hi,hj,e⟩ σ
  let f := σ ∘ s ∘ σ.symm
  have eq : (a.map σ).map f = (a.map s).map σ := by
    simp [f,List.map_map,Function.comp_def]
  refine ⟨σ z,f,rfl,(degMap σ H z).trans d,by rw [redMap,h,eq,setMap],?_,
    σ i,σ j,l.map σ,σ u,σ v,σ w,σ x,σ y,σ k,σ p,σ q,by rw [ha]; rfl,
    by simp [moved,hi,f],by simp [moved,hj,f],?_⟩
  · rw [List.forall_mem_map]
    intro m hm
    obtain ⟨c,bc,n,g⟩ := bs m hm
    exact ⟨c.map σ,by simp [moved,bc,f],by simpa [f,List.forall_mem_map,adjMap] using n,
      pairsMap σ g⟩
  · rw [eq]
    simpa only [f,Function.comp_apply,Equiv.symm_apply_apply,adjMap,Independent,
      List.forall_mem_map] using e

private theorem assemble {k m : ℕ} {skip : Bool} {P : Extra} {b : Blocks}
    (inv : Invariant P) (hr : r ∈ G.low 5) (hl : Lists (G.red r) l) (hd : Degrees G k l)
    (he : RowEdges G skip m l) (hb : ∀ i ∈ l, Lists (block G r i) (b i))
    (hR : Lists (rest G r) R) (hp : P G l b R) :
    ∃ H, Leaf H k skip m P := by
  have len : (l.flatMap b).length = (layer G r).card := by
    rw [List.length_flatMap, ← List.sum_toFinset _ hl.1, hl.2, layer, card_biUnion (apart G r)]
    exact sum_congr rfl fun i hi => (hb i (hl.mem.mpr hi)).len
  have mem : ∀ x, x ∈ l.flatMap b ↔ x ∈ layer G r := by
    intro x
    rw [List.mem_flatMap, layer, mem_biUnion]
    exact exists_congr fun i => by
      rw [hl.mem]
      exact and_congr_right fun hi => (hb i (hl.mem.mpr hi)).mem
  obtain ⟨σ,hσ⟩ := numbering (r :: (l ++ l.flatMap b ++ R)) (by
    simp only [List.length_cons, List.length_append, len, hl.len, hR.len]
    have := partition G r
    omega) (by
    intro x
    simp only [List.mem_cons, List.mem_append, mem, hl.mem, hR.mem, rest, mem_sdiff,
      mem_univ, mem_insert]
    tauto)
  let τ := σ.symm
  have eq : List.finRange 32 = τ r :: (l.map τ ++ (l.map τ).flatMap (move τ b) ++ R.map τ) := by
    have tmp := congrArg (List.map σ.symm) hσ
    simp only [List.map_map,Equiv.symm_comp_self,List.map_id,List.map_cons,List.map_append,
      List.map_flatMap] at tmp
    simp only [List.flatMap_map,moved]
    exact tmp
  have root : τ r = 0 := by
    have e := congrArg (fun w : Row => w[0]?) eq
    exact (Option.some.inj (show some (0 : V) = some (τ r) from e)).symm
  have ll : (l.map τ).length = 5 := by rw [List.length_map,hl.len,G.mem_low.mp hr]
  have pre : (List.finRange 32).drop 1 = l.map τ ++ ((l.map τ).flatMap (move τ b) ++ R.map τ) := by
    rw [eq,List.append_assoc]; rfl
  have row : firstRow = l.map τ := by
    have e := congrArg (List.take 5) pre
    rw [show (5 : ℕ) = (l.map τ).length from ll.symm,List.take_left,ll] at e
    exact e
  have cut := congrArg (List.drop 5) pre
  rw [← ll,List.drop_left,ll] at cut
  have hr' : τ r ∈ (G.relabel τ.symm).low 5 :=
    (G.relabel τ.symm).mem_low.mpr ((degMap τ G r).trans (G.mem_low.mp hr))
  refine ⟨G.relabel τ.symm,move τ b,R.map τ,?_,?_,?_⟩
  · rw [row]
    exact cut
  · rw [← root,row]
    refine layout hr' ?_ (degreesMap τ hd) (rowMap τ he) ?_ ?_
    · rw [redMap]
      exact listsMap τ hl
    · simp only [List.forall_mem_map,moved,blockMap]
      exact fun i hi => listsMap τ (hb i hi)
    · rw [restMap]
      exact listsMap τ hR
  · rw [row]
    exact inv hp τ

def twiceEdges (G : Graph) (S : Finset V) := ∑ x ∈ S, (G.red x ∩ S).card

private def Matching (G : Graph) (S : Finset V) :=
  ∀ x ∈ S, (G.red x ∩ S).card ≤ 1

private theorem neighborhood (G : Graph) (r : V) : Matching G (G.red r) :=
  fun _ h => G.c4 (distinct h).symm

private theorem Matching.sub (h : Matching G S) (ht : T ⊆ S) : Matching G T :=
  fun x hx => (card_le_card (inter_subset_inter (Subset.refl _) ht)).trans (h x (ht hx))

private theorem Matching.only (h : Matching G S) (ha : x ∈ S) (hb : y ∈ S)
    (e : G.adj x y) (hc : z ∈ S) (f : G.adj x z) : z = y :=
  card_le_one.mp (h x ha) _ (mem_inter.mpr ⟨f,hc⟩) _ (mem_inter.mpr ⟨e,hb⟩)

private theorem Matching.bound (h : Matching G S) : twiceEdges G S ≤ S.card := by
  simpa [twiceEdges] using sum_le_card_nsmul S (fun x => (G.red x ∩ S).card) 1 h

private theorem Matching.full (h : Matching G S) (he : twiceEdges G S = S.card)
    (hx : x ∈ S) : ∃ y ∈ S, G.adj x y := by
  have hh := (sum_eq_sum_iff_of_le (f := fun x => (G.red x ∩ S).card)
    (g := fun _ => 1) h).mp (by simpa [twiceEdges] using he) x hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.red x ∩ S).card by omega)
  exact ⟨y,(mem_inter.mp hy).2,(mem_inter.mp hy).1⟩

private theorem noEdges (h : twiceEdges G S = 0) (a : x ∈ S) (b : y ∈ S) : ¬G.adj x y := by
  intro e
  have h0 := (sum_eq_zero_iff_of_nonneg (s := S) (f := fun i => (G.red i ∩ S).card)
    (fun _ _ => Nat.zero_le _)).mp h x a
  exact (card_pos.mpr ⟨y,mem_inter.mpr ⟨e,b⟩⟩).ne' h0

private theorem removeIso (ha : x ∈ S) (hn : ∀ y ∈ S, ¬G.adj x y) :
    twiceEdges G (S.erase x) = twiceEdges G S := by
  have h0 : G.red x ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    hn y (mem_inter.mp hy).2 (mem_inter.mp hy).1
  unfold twiceEdges
  rw [← sum_erase_add _ _ ha, h0, card_empty, add_zero]
  refine sum_congr rfl fun y hy => ?_
  rw [inter_erase, erase_eq_of_notMem (by
    intro he
    exact hn y (mem_erase.mp hy).2 (G.symm.mp (mem_inter.mp he).1))]

private theorem removePair (h : Matching G S) (ha : x ∈ S) (hb : y ∈ S) (e : G.adj x y) :
    twiceEdges G ((S.erase x).erase y) + 2 = twiceEdges G S := by
  have hb' := mem_erase.mpr ⟨(distinct e).symm,hb⟩
  have one (a b : V) (u : a ∈ S) (v : b ∈ S) (w : G.adj a b) :
      (G.red a ∩ S).card = 1 :=
    le_antisymm (h a u) (card_pos.mpr ⟨b,mem_inter.mpr ⟨w,v⟩⟩)
  unfold twiceEdges
  rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hb', one _ _ ha hb e,
    one _ _ hb ha (G.symm.mp e), add_assoc]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨ny,hz⟩ := mem_erase.mp hz
  obtain ⟨nx,hz⟩ := mem_erase.mp hz
  rw [inter_erase, inter_erase, erase_eq_of_notMem (show x ∉ G.red z ∩ S from fun u =>
    ny (h.only ha hb e hz (G.symm.mp (mem_inter.mp u).1))),
    erase_eq_of_notMem (show y ∉ G.red z ∩ S from fun u =>
    nx (h.only hb ha (G.symm.mp e) hz (G.symm.mp (mem_inter.mp u).1)))]

private theorem pairFront {n : ℕ} (h : Matching G S) (ha : x ∈ S) (hb : y ∈ S)
    (e : G.adj x y) (ht : Lists ((S.erase x).erase y) t) (hp : Pairs G n t) :
    Lists S (x :: y :: t) ∧ Pairs G (n+1) (x :: y :: t) := by
  refine ⟨(ht.push (mem_erase.mpr ⟨(distinct e).symm,hb⟩)).push ha,
    x,y,t,rfl,e,?_,hp⟩
  intro z hz
  obtain ⟨ny,u⟩ := mem_erase.mp (ht.mem.mp hz)
  obtain ⟨nx,v⟩ := mem_erase.mp u
  exact ⟨fun f => ny (h.only ha hb e v f), fun f => nx (h.only hb ha (G.symm.mp e) v f)⟩

private theorem pack {S : Finset V} (h : Matching G S) : ∃ (m : ℕ) (l : Row),
    twiceEdges G S = 2*m ∧ Lists S l ∧ Pairs G m l := by
  by_cases a : ∃ x ∈ S, ∃ y ∈ S, G.adj x y
  · obtain ⟨x,hx,y,hy,e⟩ := a
    have d := removePair h hx hy e
    obtain ⟨n,t,hn,ht,hp⟩ := pack (h.sub ((erase_subset y (S.erase x)).trans (erase_subset x S)))
    exact ⟨n+1,x :: y :: t,by omega,pairFront h hx hy e ht hp⟩
  · push Not at a
    refine ⟨0,S.toList,?_,listing S,fun x hx y hy => a x (mem_toList.mp hx) y (mem_toList.mp hy)⟩
    exact sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
      a x hx y (mem_inter.mp hy).2 (mem_inter.mp hy).1)
termination_by twiceEdges G S
decreasing_by omega

private theorem pick (G : Graph) (o : Option V) (S : Finset V) (pos : 0 < S.card)
    (cap : ∀ u, o = some u → (G.red u ∩ S).card ≤ 1) :
    ∃ a ∈ S, ∀ u, o = some u → ∀ x ∈ S.erase a, ¬G.adj u x := by
  by_cases he : ∃ u, o = some u ∧ ∃ x ∈ S, G.adj u x
  · obtain ⟨u,rfl,x,hx,e⟩ := he
    refine ⟨x,hx,fun v eq y hy f => ?_⟩
    obtain rfl := Option.some.inj eq
    exact (mem_erase.mp hy).1 (card_le_one.mp (cap u rfl) _
      (mem_inter.mpr ⟨f,(mem_erase.mp hy).2⟩) _ (mem_inter.mpr ⟨e,hx⟩))
  obtain ⟨x,hx⟩ := card_pos.mp pos
  exact ⟨x,hx,fun u hu y hy f => he ⟨u,hu,y,(mem_erase.mp hy).2,f⟩⟩

private theorem greedy (G : Graph) (R : Row) (S : Finset V)
    (cap : ∀ u ∈ R, (G.red u ∩ S).card ≤ 1) :
    ∃ l, Lists S l ∧ BlockSB G R l := by
  cases R with
  | nil => exact ⟨S.toList,listing S,by simp [BlockSB]⟩
  | cons u R =>
    by_cases h : 0 < S.card
    · obtain ⟨x,hx,hn⟩ := pick G (some u) S h (by
        intro v e
        obtain rfl := Option.some.inj e
        exact cap u (by simp))
      obtain ⟨t,ht,hs⟩ := greedy G R (S.erase x) fun v hv =>
        (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))).trans
          (cap v (List.mem_cons_of_mem _ hv))
      refine ⟨x :: t,ht.push hx,?_⟩
      rintro (_|j) hj v hv
      · obtain rfl := Option.some.inj hv
        exact fun y hy => hn u rfl y (ht.mem.mp hy)
      exact hs j (by omega) v hv
    · rw [card_eq_zero.mp (by omega : S.card = 0)]
      exact ⟨[],by simp [Lists],by simp [BlockSB]⟩

private theorem capBlock (hi : i ∈ G.red r) (hu : x ∈ rest G r) :
    (G.red x ∩ block G r i).card ≤ 1 :=
  (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
    (G.c4 (show x ≠ i by rintro rfl; exact (remote hu).2.1 hi))

private theorem allBlocks (hl : Lists (G.red r) l) (hR : Lists (rest G r) R) :
    ∃ b : Blocks, (∀ i ∈ l, Lists (block G r i) (b i)) ∧ ∀ i ∈ l, BlockSB G R (b i) := by
  have hex (i : V) : ∃ t, Lists (block G r i) t ∧ (i ∈ l → BlockSB G R t) := by
    by_cases hi : i ∈ l
    · obtain ⟨t,ht,hs⟩ := greedy G R (block G r i) fun u hu =>
        capBlock (hl.mem.mp hi) (hR.mem.mp hu)
      exact ⟨t,ht,fun _ => hs⟩
    exact ⟨_,listing _,fun h => (hi h).elim⟩
  choose b hb hs using hex
  exact ⟨b,fun i _ => hb i,hs⟩

private theorem high (h : x ∉ G.low 5) : G.deg x = 6 :=
  ((c4_b21_n32_exact_reduction G).1 x).resolve_left (mt G.mem_low.mpr h)

private theorem addHigh {n : ℕ} (ht : Lists (S ∩ G.low 5) t) (hn : (S ∩ G.low 5).card = n) :
    ∃ R, Lists S R ∧ Degrees G n R ∧ R.take n = t := by
  let a := (S \ G.low 5).toList
  have ha : Lists (S \ G.low 5) a := listing _
  have len := ht.len.trans hn
  refine ⟨t ++ a,⟨List.nodup_append.mpr ⟨ht.1,ha.1,?_⟩,?_⟩,?_,?_⟩
  · intro x hx y hy e
    subst y
    exact (mem_sdiff.mp (ha.mem.mp hy)).2 (mem_inter.mp (ht.mem.mp hx)).2
  · rw [List.toFinset_append, ht.2, ha.2]
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · rw [← len, Degrees, List.take_left, List.drop_left]
    exact ⟨fun _ h => G.mem_low.mp (mem_inter.mp (ht.mem.mp h)).2,
      fun _ h => high (mem_sdiff.mp (ha.mem.mp h)).2,by simp⟩
  · rw [← len, List.take_left]

private theorem ordinaryLeaf {k m : ℕ} {skip : Bool} (hr : r ∈ G.low 5)
    (hl : Lists (G.red r) l) (hd : Degrees G k l) (he : RowEdges G skip m l)
    (hk : (G.red r ∩ G.low 5).card = k)
    (h1 : k = 1 → ∀ u ∈ G.low 5, 1 ≤ (G.red u ∩ G.low 5).card) :
    ∃ H, Leaf H k skip m (fun D => ordinary D k) := by
  obtain ⟨R,hR,dR,_⟩ := addHigh (S := rest G r) (G := G) (listing _) rfl
  obtain ⟨b,hb,hs⟩ := allBlocks hl hR
  refine assemble (ordinaryInv k) hr hl hd he hb hR ⟨⟨_,dR,fun h => ?_⟩,?_,hs⟩
  · have := lowPartition hr
    have := (lowSizes G).1
    omega
  · intro h u hu du
    have lu : u ∈ G.low 5 := G.mem_low.mpr du
    obtain ⟨v,hv⟩ := card_pos.mp (h1 h u lu)
    exact ⟨v,hR.mem.mpr (mem_inter.mp (lowClosed hr (mem_inter.mpr ⟨hR.mem.mp hu,lu⟩) hv)).1,
      G.mem_low.mp (mem_inter.mp hv).2,(mem_inter.mp hv).1⟩

private theorem allHigh (h : (G.red r ∩ G.low 5).card = 0) (hi : i ∈ G.red r) :
    G.deg i = 6 :=
  high fun u => (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,u⟩⟩).ne' h

private theorem pairedRow (hi : i ∈ G.red r) (hj : j ∈ G.red r) (e : G.adj i j) :
    ∃ m t, twiceEdges G (G.red r) = 2*(m+1) ∧ Lists (G.red r) (i :: j :: t) ∧
      Pairs G (m+1) (i :: j :: t) := by
  have h := neighborhood G r
  have d := removePair h hi hj e
  obtain ⟨n,t,hn,ht,hp⟩ := pack (h.sub ((erase_subset j ((G.red r).erase i)).trans
    (erase_subset i (G.red r))))
  exact ⟨n,t,by omega,pairFront h hi hj e ht hp⟩

private theorem startRow (hi : i ∈ G.red r) :
    ∃ (iso : Bool) (m : ℕ) (t : Row), twiceEdges G (G.red r) = 2*m ∧
      Lists (G.red r) (i :: t) ∧ RowEdges G iso m (i :: t) ∧
      (iso = true ↔ ∀ j ∈ G.red r, ¬G.adj i j) ∧ (iso = false → 0 < m) := by
  by_cases a : ∃ j ∈ G.red r, G.adj i j
  · obtain ⟨j,hj,e⟩ := a
    obtain ⟨n,t,hn,ht,hp⟩ := pairedRow hi hj e
    exact ⟨false,n+1,j :: t,hn,ht,hp,iff_of_false (by decide) (fun u => u j hj e),
      fun _ => Nat.succ_pos _⟩
  push Not at a
  obtain ⟨n,t,hn,ht,hp⟩ := pack ((neighborhood G r).sub (erase_subset i _))
  exact ⟨true,n,t,(removeIso hi a).symm.trans hn,ht.push hi,
    ⟨i,t,rfl,fun x hx => a x (mem_erase.mp (ht.mem.mp hx)).2,hp⟩,iff_of_true rfl a,
    by simp⟩

private theorem oneLow (hk : (G.red r ∩ G.low 5).card = 1) :
    ∃ i ∈ G.red r, i ∈ G.low 5 ∧ (∀ t, Lists (G.red r) (i :: t) → Degrees G 1 (i :: t)) := by
  obtain ⟨i,he⟩ := card_eq_one.mp hk
  obtain ⟨hi,li⟩ := mem_inter.mp (show i ∈ G.red r ∩ G.low 5 by simp [he])
  refine ⟨i,hi,li,fun t ht => ⟨?_,?_,by simp⟩⟩
  · simpa using G.mem_low.mp li
  · intro x hx
    apply high
    intro lx
    have a : x ∈ G.red r ∩ G.low 5 :=
      mem_inter.mpr ⟨ht.mem.mp (List.mem_cons_of_mem _ hx),lx⟩
    rw [he, mem_singleton] at a
    subst x
    exact (List.nodup_cons.mp ht.1).1 hx

private structure Four (G : Graph) (S : Finset V) : Prop where
  matchings : Matching G S
  size : S.card = 4
  full : twiceEdges G S = 4

private theorem Four.mate (h : Four G S) (hx : x ∈ S) : ∃ y ∈ S, G.adj x y :=
  h.matchings.full (h.full.trans h.size.symm) hx

private theorem Four.two (h : Four G S) (hx : x ∈ S) (hy : y ∈ S) (e : G.adj x y) :
    ((S.erase x).erase y).card = 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨(distinct e).symm,hy⟩),
    card_erase_of_mem hx,h.size]

private theorem Four.finish (h : Four G S) (hx : x ∈ S) (hy : y ∈ S) (e : G.adj x y)
    (hz : z ∈ (S.erase x).erase y) :
    ∃ w, w ∈ ((S.erase x).erase y).erase z ∧ G.adj z w ∧
      Lists S [x,y,z,w] ∧ Pairs G 2 [x,y,z,w] := by
  let T := (S.erase x).erase y
  have ht := h.matchings.sub ((erase_subset y (S.erase x)).trans (erase_subset x S))
  have card : T.card = 2 := h.two hx hy e
  have vol := removePair h.matchings hx hy e
  have hf : twiceEdges G T = T.card := by
    rw [card]
    have := h.full
    unfold T
    omega
  obtain ⟨w,hw,f⟩ := ht.full hf hz
  have hw' := mem_erase.mpr ⟨(distinct f).symm,hw⟩
  have emp : (T.erase z).erase w = ∅ := by
    rw [← card_eq_zero,card_erase_of_mem hw',card_erase_of_mem hz,card]
  have pair := pairFront (n := 0) ht hz hw f (t := []) (by rw [emp]; simp [Lists])
    (by simp [Pairs,Independent])
  exact ⟨w,hw',f,pairFront h.matchings hx hy e pair.1 pair.2⟩

private theorem Four.order (h : Four G S) (hx : x ∈ S) :
    ∃ y z w, Lists S [x,y,z,w] ∧ Pairs G 2 [x,y,z,w] := by
  obtain ⟨y,hy,e⟩ := h.mate hx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((S.erase x).erase y).card by rw [h.two hx hy e]; decide)
  obtain ⟨w,_,_,hp⟩ := h.finish hx hy e hz
  exact ⟨y,z,w,hp⟩

/-- Select the first pair using the first remainder vertex. Either endpoint
of the other pair can still be placed third. -/
private theorem Four.ordered (h : Four G S) (R : Row)
    (cap : ∀ u ∈ R, (G.red u ∩ S).card ≤ 1) :
    ∃ l, Lists S l ∧ firstBlock G true R l := by
  obtain ⟨a,ha,na⟩ := pick G R[0]? S (by rw [h.size]; decide)
    fun u hu => cap u (List.mem_of_getElem? hu)
  obtain ⟨b,hb,e⟩ := h.mate ha
  obtain ⟨c,hc,nc⟩ := pick G R[1]? ((S.erase a).erase b) (by rw [h.two ha hb e]; decide)
    fun u hu => (card_le_card (inter_subset_inter (Subset.refl _)
      ((erase_subset _ _).trans (erase_subset _ _)))).trans (cap u (List.mem_of_getElem? hu))
  obtain ⟨d,hd,_,hl,hp⟩ := h.finish ha hb e hc
  refine ⟨_,hl,hp,?_,?_⟩
  · intro u hu x hx
    apply na u hu
    exact mem_erase.mpr ⟨by rintro rfl; exact (List.nodup_cons.mp hl.1).1 hx,
      hl.mem.mp (List.mem_cons_of_mem _ hx)⟩
  · intro u hu x hx
    simp at hx
    subst x
    exact nc u hu d hd

private theorem blockMatch (G : Graph) (r i : V) : Matching G (block G r i) :=
  (neighborhood G i).sub sdiff_subset

private theorem blockSize (hn : ∀ j ∈ G.red r, ¬G.adj i j) :
    block G r i = (G.red i).erase r := by
  ext x
  simp only [block,mem_sdiff,mem_insert,not_or,mem_erase]
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,fun v => hn x v h.2⟩⟩

private structure Sparse (G : Graph) (r z : V) : Prop where
  root : r ∈ G.low 5
  low : z ∈ G.low 5
  single : rest G r = {z}
  sizes : ∀ i ∈ G.red r, (block G r i).card = 5

private theorem sparseRoot (hr : r ∈ G.low 5) (k : (G.red r ∩ G.low 5).card = 0)
    (m : twiceEdges G (G.red r) = 0) : ∃ z, Sparse G r z := by
  have hs (i) (hi : i ∈ G.red r) : (block G r i).card = 5 := by
    rw [blockSize (fun _ hj => noEdges m hi hj),card_erase_of_mem (G.symm.mp hi),
      show (G.red i).card = 6 from allHigh k hi]
  have count : (layer G r).card = 25 := by
    rw [layer,card_biUnion (apart G r),sum_const_nat hs,G.mem_low.mp hr]
  have hp := partition G r
  rw [G.mem_low.mp hr] at hp
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (rest G r).card = 1 by omega)
  have := lowPartition hr
  have := (lowSizes G).1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (rest G r ∩ G.low 5).card by omega)
  rw [hz,mem_inter,mem_singleton] at hu
  exact ⟨z,hr,hu.1 ▸ hu.2,hz,hs⟩

private theorem Sparse.cap (h : Sparse G r z) (hj : j ∈ G.red r) :
    (G.red z ∩ block G r j).card ≤ 1 :=
  capBlock hj (by simp [h.single])

private theorem Sparse.reach (h : Sparse G r z) (hi : i ∈ G.red r) (hx : x ∈ block G r i)
    (hj : j ∈ G.red r) (hn : ¬G.adj z x ∨ (i ≠ j ∧ (G.red x ∩ block G r i).card = 0)) :
    ∃ y ∈ block G r j, G.adj x y := by
  let f := fun a => (G.red x ∩ block G r a).card
  have cap (a) (ha : a ∈ G.red r) : f a ≤ 1 :=
    (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
      (G.c4 (show x ≠ a by rintro rfl; exact (outside hx).2 ha))
  have sub : G.red x \ layer G r ⊆ insert i (G.red x ∩ {z}) := by
    intro w hw
    obtain ⟨e,n⟩ := mem_sdiff.mp hw
    by_cases hw : w ∈ G.red r
    · exact mem_insert.mpr (.inl (unique (outside hx).1 e hw (G.symm.mp (mem_sdiff.mp hx).1) hi))
    have ne : w ≠ r := by rintro rfl; exact (outside hx).2 (G.symm.mp e)
    have hw' : w ∈ rest G r := mem_sdiff.mpr ⟨by simp [ne,hw],n⟩
    rw [h.single] at hw'
    exact mem_insert_of_mem (mem_inter.mpr ⟨e,hw'⟩)
  have bound := (card_le_card sub).trans (card_insert_le _ _)
  have cov : (G.red x ∩ layer G r).card ≤ ∑ a ∈ G.red r, f a := by
    rw [layer,inter_biUnion]
    exact card_biUnion_le
  have d : (G.red x).card = 6 := highBlock h.root hi hx
  have q := card_sdiff_add_card_inter (G.red x) (layer G r)
  have sz := G.mem_low.mp h.root
  have hit : f j = 1 := by
    rcases hn with u | ⟨ne,u⟩
    · have he : G.red x ∩ {z} = ∅ := by
        ext w
        simp [show z ∉ G.red x from mt G.symm.mp u]
      rw [he,card_empty] at bound
      apply (sum_eq_sum_iff_of_le (g := fun _ => 1) cap).mp _ j hj
      refine le_antisymm (sum_le_sum cap) (le_trans ?_ cov)
      simp only [sum_const,smul_eq_mul,mul_one]
      omega
    · have cap' (a) (ha : a ∈ (G.red r).erase i) := cap a (mem_erase.mp ha).2
      have b := card_le_card (inter_subset_right (s₁ := G.red x) (s₂ := ({z} : Finset V)))
      rw [card_singleton] at b
      rw [← sum_erase_add _ _ hi,show f i = 0 from u,add_zero] at cov
      apply (sum_eq_sum_iff_of_le (g := fun _ => 1) cap').mp _ j (mem_erase.mpr ⟨ne.symm,hj⟩)
      refine le_antisymm (sum_le_sum cap') (le_trans ?_ cov)
      simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi]
      omega
  have pos : 0 < (G.red x ∩ block G r j).card := hit.ge
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨y,(mem_inter.mp hy).2,(mem_inter.mp hy).1⟩

private structure Center (G : Graph) (r z i x : V) : Prop where
  mem : x ∈ block G r i
  edge : G.adj z x
  zero : (G.red x ∩ block G r i).card = 0
  four : Four G ((block G r i).erase x)

/-- Odd order and even degree sum force an isolated vertex in each block.
Only the neighbor of z can be isolated. -/
private theorem Sparse.center (h : Sparse G r z) (hi : i ∈ G.red r) :
    ∃ x, Center G r z i x := by
  let S := block G r i
  have hm := blockMatch G r i
  have size := h.sizes i hi
  have miss : ∃ x ∈ S, (G.red x ∩ S).card = 0 := by
    by_contra! a
    have d : twiceEdges G S = S.card * 1 := sum_const_nat fun x hx =>
      le_antisymm (hm x hx) (Nat.pos_of_ne_zero (a x hx))
    obtain ⟨k,hk⟩ := G.even_sum S
    change twiceEdges G S = k + k at hk
    change S.card = 5 at size
    omega
  obtain ⟨x,hx,zero⟩ := miss
  have no (y) (hy : y ∈ S) : ¬G.adj x y := fun e =>
    (card_pos.mpr ⟨y,mem_inter.mpr ⟨e,hy⟩⟩).ne' zero
  have e : G.adj z x := by
    by_contra ne
    obtain ⟨y,hy,f⟩ := h.reach hi hx hi (.inl ne)
    exact no y hy f
  have sz : (S.erase x).card = 4 := by rw [card_erase_of_mem hx, show S.card = 5 from size]
  have sub := hm.sub (erase_subset x S)
  refine ⟨x,hx,e,zero,sub,sz,?_⟩
  have full : twiceEdges G (S.erase x) = (S.erase x).card * 1 := by
    apply sum_const_nat
    intro w hw
    obtain ⟨ne,hw'⟩ := mem_erase.mp hw
    have hn : ¬G.adj z w := fun f => ne (card_le_one.mp (h.cap hi) _
      (mem_inter.mpr ⟨f,hw'⟩) _ (mem_inter.mpr ⟨e,hx⟩))
    obtain ⟨y,hy,f⟩ := h.reach hi hw' hi (.inl hn)
    have ny : y ≠ x := by rintro rfl; exact no w hw' (G.symm.mp f)
    exact le_antisymm (sub w hw) (card_pos.mpr ⟨y,mem_inter.mpr ⟨f,mem_erase.mpr ⟨ny,hy⟩⟩⟩)
  exact full.trans (by rw [sz])

private theorem Sparse.cross (h : Sparse G r z) (hi : i ∈ G.red r) (hj : j ∈ G.red r)
    (ne : i ≠ j) (c : Center G r z i x) {a : V} (ha : a ∈ block G r i) :
    ∃ b ∈ block G r j, G.adj a b := by
  apply h.reach hi ha hj
  by_cases e : G.adj z a
  · have eq := card_le_one.mp (h.cap hi) _ (mem_inter.mpr ⟨e,ha⟩) _ (mem_inter.mpr ⟨c.edge,c.mem⟩)
    exact .inr ⟨ne,eq.symm ▸ c.zero⟩
  exact .inl e

private theorem other (hj : j ∈ G.red r)
    {a b d : V} (ha : a ∈ block G r i) (hb : b ∈ block G r j) (hd : d ∈ block G r j)
    (e : G.adj a b) (f : G.adj a d) : b = d :=
  unique (show a ≠ j by rintro rfl; exact (outside ha).2 hj) e (mem_sdiff.mp hb).1
    f (mem_sdiff.mp hd).1

private theorem Sparse.transfer (h : Sparse G r z) (hi : i ∈ G.red r) (hj : j ∈ G.red r)
    (ne : i ≠ j) (c : Center G r z i x) (d : Center G r z j y) (e : G.adj x y)
    {a : V} (ha : a ∈ (block G r i).erase x) :
    ∃ b ∈ (block G r j).erase y, G.adj a b := by
  obtain ⟨b,hb,f⟩ := h.cross hi hj ne c (mem_erase.mp ha).2
  have nb : b ≠ y := by
    rintro rfl
    exact (mem_erase.mp ha).1 (other hi d.mem (mem_erase.mp ha).2 c.mem
      (G.symm.mp f) (G.symm.mp e))
  exact ⟨b,mem_erase.mpr ⟨nb,hb⟩,f⟩

private def Ordered (G : Graph) (r i x : V) (l : Row) :=
  Lists ((block G r i).erase x) l ∧ Pairs G 2 l

private theorem Center.any (h : Center G r z i x) : ∃ l, Ordered G r i x l := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((block G r i).erase x).card by rw [h.four.size]; decide)
  obtain ⟨b,c,d,hp⟩ := h.four.order ha
  exact ⟨_,hp⟩

/-- Two matched pairs cannot be linked in parallel, since the four endpoints
would form a quadrilateral. This fixes the crossing order. -/
private theorem crossing (h : Sparse G r z) (hi : i ∈ G.red r) (hj : j ∈ G.red r)
    (ne : i ≠ j) (u : Center G r z i x) (v : Center G r z j y) (xy : G.adj x y) :
    ∃ a c d e f g k p, Ordered G r i x [a,c,d,e] ∧ Ordered G r j y [f,g,k,p] ∧
      G.adj a f ∧ G.adj c k ∧ G.adj d g ∧ G.adj e p := by
  let A := (block G r i).erase x
  let B := (block G r j).erase y
  have irr {a b} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b := by
    rintro rfl
    exact disjoint_left.mp (apart G r hi hj ne) (mem_erase.mp ha).2 (mem_erase.mp hb).2
  have inj {a c b} (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ B)
      (e : G.adj a b) (f : G.adj c b) : a = c :=
    other hi (mem_erase.mp hb).2 (mem_erase.mp ha).2 (mem_erase.mp hc).2
      (G.symm.mp e) (G.symm.mp f)
  have out {a b d} (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ B)
      (e : G.adj a b) (f : G.adj a d) : b = d :=
    other hj (mem_erase.mp ha).2 (mem_erase.mp hb).2 (mem_erase.mp hd).2 e f
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by rw [show A.card = 4 from u.four.size]; decide)
  obtain ⟨c,hc,ac⟩ := u.four.mate ha
  obtain ⟨f,hf,af⟩ := h.transfer hi hj ne u v xy ha
  obtain ⟨k,hk,ck⟩ := h.transfer hi hj ne u v xy hc
  obtain ⟨g,hg,fg⟩ := v.four.mate hf
  have kf : k ≠ f := by rintro rfl; exact distinct ac (inj ha hc hk af ck)
  have kg : k ≠ g := by
    rintro rfl
    exact irr hc hf (unique (irr ha hk) ac (G.symm.mp ck) af (G.symm.mp fg))
  obtain ⟨d,hd,gd⟩ := h.transfer hj hi ne.symm v u (G.symm.mp xy) hg
  have da : d ≠ a := by rintro rfl; exact distinct fg (out hd hf hg af (G.symm.mp gd))
  have dc : d ≠ c := by rintro rfl; exact kg (out hd hk hg ck (G.symm.mp gd))
  obtain ⟨e,he,_,pa⟩ := u.four.finish ha hc ac (z := d)
    (mem_erase.mpr ⟨dc,mem_erase.mpr ⟨da,hd⟩⟩)
  obtain ⟨p,_,_,pb⟩ := v.four.finish hf hg fg (z := k)
    (mem_erase.mpr ⟨kg,mem_erase.mpr ⟨kf,hk⟩⟩)
  obtain ⟨ed,he⟩ := mem_erase.mp he
  obtain ⟨ec,he⟩ := mem_erase.mp he
  obtain ⟨ea,he⟩ := mem_erase.mp he
  obtain ⟨w,hw,ew⟩ := h.transfer hi hj ne u v xy he
  refine ⟨a,c,d,e,f,g,k,p,pa,pb,af,ck,G.symm.mp gd,?_⟩
  have mem := pb.1.mem.mpr hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (ea (inj he ha hw ew af)).elim
  · exact (ed (inj he hd hw ew (G.symm.mp gd))).elim
  · exact (ec (inj he hc hw ew ck)).elim
  exact ew

private theorem Sparse.image (h : Sparse G r z) {s : V → V}
    (hc : ∀ i ∈ G.red r, Center G r z i (s i)) : (G.red r).image s = G.red z := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (hc i hi).edge
  · rw [card_image_of_injOn,G.mem_low.mp h.root,G.mem_low.mp h.low]
    intro i hi j hj e
    by_contra ne
    exact disjoint_left.mp (apart G r hi hj ne) (hc i hi).mem (e.symm ▸ (hc j hj).mem)

private theorem specialLeaf {s : V → V} {a c d e f g k p : V} {edge : Bool}
    (h : Sparse G r z) (hk : (G.red r ∩ G.low 5).card = 0)
    (hm : twiceEdges G (G.red r) = 0)
    (hc : ∀ i ∈ G.red r, Center G r z i (s i))
    (hi : i ∈ G.red r) (hj : j ∈ G.red r) (ne : i ≠ j)
    (u : Ordered G r i (s i) [a,c,d,e]) (v : Ordered G r j (s j) [f,g,k,p])
    (extra : if edge then G.adj (s i) (s j) ∧ G.adj a f ∧ G.adj c k ∧ G.adj d g ∧ G.adj e p
      else (∀ x ∈ G.red z, ∀ y ∈ G.red z, ¬G.adj x y) ∧ G.adj (s i) f ∧ G.adj a (s j)) :
    ∃ H, Leaf H 0 false 0 (fun D => special D edge) := by
  let t := (((G.red r).erase i).erase j).toList
  let l := i :: j :: t
  have hl : Lists (G.red r) l :=
    ((listing _).push (mem_erase.mpr ⟨ne.symm,hj⟩)).push hi
  have hd : Degrees G 0 l := ⟨by simp,fun _ hx => allHigh hk (hl.mem.mp hx),Nat.zero_le _⟩
  have he : RowEdges G false 0 l := fun _ hx _ hy => noEdges hm (hl.mem.mp hx) (hl.mem.mp hy)
  have hR : Lists (rest G r) [z] := by simp [Lists,h.single]
  have hs : G.red z = (l.map s).toFinset := by
    rw [← h.image hc]
    ext w
    simp only [List.mem_toFinset,List.mem_map,hl.mem,mem_image]
  choose! tail ht using fun q hq => (hc q hq).any
  let T : Blocks := fun q => if q = i then [a,c,d,e] else if q = j then [f,g,k,p] else tail q
  have ho (q) (hq : q ∈ l) : Ordered G r q (s q) (T q) := by
    unfold T
    split
    · subst q; exact u
    split
    · subst q; exact v
    exact ht q (hl.mem.mp hq)
  let b : Blocks := fun q => s q :: T q
  have hb (q) (hq : q ∈ l) : Lists (block G r q) (b q) :=
    (ho q hq).1.push (hc q (hl.mem.mp hq)).mem
  refine assemble (specialInv edge) h.root hl hd he hb hR ⟨z,s,rfl,G.mem_low.mp h.low,hs,?_,i,j,t,a,c,d,e,f,g,k,p,
    rfl,by simp [b,T],by simp [b,T,ne.symm],?_⟩
  · intro q hq
    refine ⟨T q,rfl,?_,(ho q hq).2⟩
    intro w hw e'
    exact (card_pos.mpr ⟨w,mem_inter.mpr ⟨e',(mem_erase.mp ((ho q hq).1.mem.mp hw)).2⟩⟩).ne'
      (hc q (hl.mem.mp hq)).zero
  · cases edge
    · simp only [Bool.false_eq_true, if_false] at extra ⊢
      rw [hs] at extra
      exact ⟨fun _ hx _ hy => extra.1 _ (List.mem_toFinset.mpr hx) _ (List.mem_toFinset.mpr hy),
        extra.2⟩
    exact extra

private theorem sparseCases (p1 : Phase1) (hr : r ∈ G.low 5)
    (hk : (G.red r ∩ G.low 5).card = 0) (hm : twiceEdges G (G.red r) = 0) : False := by
  obtain ⟨z,h⟩ := sparseRoot hr hk hm
  choose! s hc using fun i hi => h.center (i := i) hi
  have cover (x) (hx : x ∈ G.red z) : ∃ i ∈ G.red r, s i = x :=
    mem_image.mp ((h.image hc).symm ▸ hx)
  by_cases a : ∃ x ∈ G.red z, ∃ y ∈ G.red z, G.adj x y
  · obtain ⟨x,hx,y,hy,e⟩ := a
    obtain ⟨i,hi,rfl⟩ := cover x hx
    obtain ⟨j,hj,rfl⟩ := cover y hy
    have ne : i ≠ j := by rintro rfl; exact G.loopless _ e
    obtain ⟨a,c,d,w,f,g,k,p,u,v,b⟩ := crossing h hi hj ne (hc i hi) (hc j hj) e
    exact p1.1 (specialLeaf (edge := true) h hk hm hc hi hj ne u v ⟨e,b⟩)
  push Not at a
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (G.red r).card by rw [G.mem_low.mp hr]; decide)
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1 < (G.red r).card by rw [G.mem_low.mp hr]; decide) i
  have u := hc i hi
  have v := hc j hj
  obtain ⟨f,hf,ef⟩ := h.cross hi hj ne.symm u u.mem
  obtain ⟨b,hb,eb⟩ := h.cross hj hi ne v v.mem
  have nf : f ≠ s j := by rintro rfl; exact a _ u.edge _ v.edge ef
  have nb : b ≠ s i := by rintro rfl; exact a _ v.edge _ u.edge eb
  obtain ⟨c,d,e,pa⟩ := u.four.order (mem_erase.mpr ⟨nb,hb⟩)
  obtain ⟨g,k,p,pb⟩ := v.four.order (mem_erase.mpr ⟨nf,hf⟩)
  exact p1.2.1 (specialLeaf (edge := false) h hk hm hc hi hj ne.symm pa pb
    ⟨a,ef,G.symm.mp eb⟩)

end B21

theorem phase1_no_k1 (p1 : Phase1) (G : Graph) (r : V) (hr : r ∈ G.low 5) :
    1 ≤ (G.red r ∩ G.low 5).card := by
  by_contra! h
  have hk : (G.red r ∩ G.low 5).card = 0 := by omega
  obtain ⟨m,l,hm,hl,he⟩ := pack (neighborhood G r)
  have hd : Degrees G 0 l := ⟨by simp,fun _ hx => allHigh hk (hl.mem.mp hx),Nat.zero_le _⟩
  have bound := (neighborhood G r).bound
  rw [G.mem_low.mp hr] at bound
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · exact sparseCases p1 hr hk hm
  · exact p1.2.2.1 (ordinaryLeaf (skip := false) (m := 1) hr hl hd he hk (by simp))
  · exact p1.2.2.2 (ordinaryLeaf (skip := false) (m := 2) hr hl hd he hk (by simp))

/-- The sum of the internal degrees is four, hence the neighborhood has two edges. -/
theorem phase2_k2_forces_two_edges (p1 : Phase1) (p2 : Phase2)
    (G : Graph) (r : V) (hr : r ∈ G.low 5) (hk : (G.red r ∩ G.low 5).card = 1) :
    twiceEdges G (G.red r) = 4 := by
  obtain ⟨i,hi,_,hd⟩ := oneLow hk
  obtain ⟨iso,m,t,hm,hl,he,_,pos⟩ := startRow hi
  have bound := (neighborhood G r).bound
  rw [G.mem_low.mp hr] at bound
  by_contra h
  have leaf := ordinaryLeaf hr hl (hd t hl) he hk (fun _ => phase1_no_k1 p1 G)
  cases iso
  · obtain rfl : m = 1 := by have := pos rfl; omega
    exact p2.2.2 leaf
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact p2.1 leaf
  exact p2.2.1 leaf

namespace B21

variable {G : Graph} {r i j x y z : V} {l t R : Row} {S T : Finset V}

private theorem lowPair (hr : r ∈ G.low 5) (hi : i ∈ G.red r) (li : i ∈ G.low 5)
    (hk : (G.red r ∩ G.low 5).card = 1) : (G.red i ∩ G.low 5).card = 1 := by
  have a : r ∈ G.red i ∩ G.low 5 := mem_inter.mpr ⟨G.symm.mp hi,hr⟩
  apply le_antisymm _ (card_pos.mpr ⟨r,a⟩)
  apply card_le_one_iff_subset_singleton.mpr
  refine ⟨r,fun x hx => mem_singleton.mpr ?_⟩
  obtain ⟨e,lx⟩ := mem_inter.mp hx
  by_contra ne
  have b := lowLink hr lx (Ne.symm ne) hi (G.symm.mp e)
  exact distinct e (card_le_one.mp hk.le _ (mem_inter.mpr ⟨hi,li⟩) _ (mem_inter.mpr ⟨b,lx⟩))

/-- A triangle in an even remainder of size at most four leaves one isolated
low vertex, which the first phase rules out. -/
private theorem lowMatching (p1 : Phase1) (hr : r ∈ G.low 5)
    (hk : (G.red r ∩ G.low 5).card = 1) :
    Matching G (rest G r ∩ G.low 5) := by
  let S := rest G r ∩ G.low 5
  intro x hx
  let X := G.red x ∩ G.low 5
  have xl : x ∈ G.low 5 := (mem_inter.mp hx).2
  have bound : X.card ≤ 2 := (c4_b21_n32_exact_reduction G).2.2.2.2.2 x xl
  have sub : X ⊆ S := lowClosed hr hx
  refine (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)).trans ?_
  change X.card ≤ 1
  by_contra! h
  have nx : x ∉ X := fun u => G.loopless x (mem_inter.mp u).1
  have count := lowPartition hr
  change S.card + _ = _ at count
  obtain ⟨_,he,hb⟩ := lowSizes G
  have := Nat.even_iff.mp he
  have cs : insert x X ⊆ S := insert_subset hx sub
  have cc : (insert x X).card = 3 := by rw [card_insert_of_notMem nx]; omega
  have := card_sdiff_add_card_eq_card cs
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (S \ insert x X).card = 1 by omega)
  obtain ⟨ws,wn⟩ := mem_sdiff.mp (show w ∈ S \ insert x X by simp [hw])
  have lw := (mem_inter.mp ws).2
  obtain ⟨y,hy⟩ := card_pos.mp (phase1_no_k1 p1 G w lw)
  have ys : y ∈ S := lowClosed hr ws hy
  obtain ⟨wy,ly⟩ := mem_inter.mp hy
  have yc : y ∈ insert x X := by
    by_contra n
    have d := mem_sdiff.mpr ⟨ys,n⟩
    rw [hw,mem_singleton] at d
    exact distinct wy d.symm
  apply wn
  refine mem_insert_of_mem (mem_inter.mpr ⟨?_,lw⟩)
  rcases mem_insert.mp yc with rfl | yc
  · exact G.symm.mp wy
  exact lowLink xl lw (fun e => wn (mem_insert.mpr (.inl e.symm))) (mem_inter.mp yc).1 wy

private theorem thirdRest (p1 : Phase1) (hr : r ∈ G.low 5)
    (hk : (G.red r ∩ G.low 5).card = 1) :
    ∃ (n : ℕ) (R : Row), n ≤ 2 ∧ Lists (rest G r) R ∧
      Degrees G (2*n) R ∧ Pairs G n (R.take (2*n)) := by
  let S := rest G r ∩ G.low 5
  have hm := lowMatching p1 hr hk
  have vol : twiceEdges G S = S.card := by
    rw [twiceEdges,← Nat.mul_one S.card]
    refine sum_const_nat fun x hx => le_antisymm (hm x hx) ?_
    obtain ⟨y,hy⟩ := card_pos.mp (phase1_no_k1 p1 G x (mem_inter.mp hx).2)
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,lowClosed hr hx hy⟩⟩
  obtain ⟨n,t,hn,ht,hp⟩ := pack hm
  have eq := vol.symm.trans hn
  obtain ⟨R,hR,dR,h⟩ := addHigh ht eq
  have bound := (lowSizes G).2.2
  have count := lowPartition hr
  change S.card + _ = _ at count
  exact ⟨n,R,by omega,hR,dR,by rw [h]; exact hp⟩

private theorem touched (hi : i ∈ G.red r) (li : i ∈ G.low 5)
    (d : twiceEdges G (G.red i) = 4) {iso : Bool}
    (isoDef : iso = true ↔ ∀ j ∈ G.red r, ¬G.adj i j)
    (hR : Lists (rest G r) R) :
    ∃ l, Lists (block G r i) l ∧ firstBlock G iso R l := by
  have h := neighborhood G i
  have ir := G.symm.mp hi
  cases iso
  · have a := mt isoDef.mpr (by decide)
    push Not at a
    obtain ⟨j,hj,e⟩ := a
    have eq : block G r i = ((G.red i).erase r).erase j := by
      ext w
      simp only [block,mem_sdiff,mem_insert,not_or,mem_erase]
      exact ⟨fun v => ⟨by rintro rfl; exact v.2.2 hj,v.2.1,v.1⟩,
        fun v => ⟨v.2.2,v.2.1,fun hw => v.1 (unique (distinct hi) hw v.2.2 hj e)⟩⟩
    have b := removePair h ir e hj
    obtain ⟨m,l,hm,hl,he⟩ := pack (blockMatch G r i)
    rw [eq] at hm
    obtain rfl : m = 1 := by omega
    exact ⟨l,hl,he⟩
  · have a := isoDef.mp rfl
    have four : Four G (block G r i) := by
      refine ⟨blockMatch G r i,?_,?_⟩
      · rw [blockSize a,card_erase_of_mem ir,G.mem_low.mp li]
      · rw [blockSize a,removeIso ir (fun j hj e => a j e hj),d]
    exact four.ordered R fun _ hu => capBlock hi (hR.mem.mp hu)

private theorem thirdLeaf (p1 : Phase1) (p2 : Phase2) (hr : r ∈ G.low 5)
    (hk : (G.red r ∩ G.low 5).card = 1) :
    ∃ (iso : Bool) (n : ℕ), n ≤ 2 ∧ ∃ H, Leaf H 1 iso 2 (fun D => thirdPhase D iso n) := by
  obtain ⟨i,hi,li,hd⟩ := oneLow hk
  obtain ⟨iso,m,t,hm,hl,he,isoDef,_⟩ := startRow hi
  have d := phase2_k2_forces_two_edges p1 p2 G r hr hk
  obtain rfl : m = 2 := by omega
  have di := phase2_k2_forces_two_edges p1 p2 G i li (lowPair hr hi li hk)
  obtain ⟨n,R,hn,hR,dR,hp⟩ := thirdRest p1 hr hk
  obtain ⟨a,ha,hs⟩ := touched hi li di isoDef hR
  obtain ⟨b,hb,sb⟩ := allBlocks hl hR
  let B : Blocks := fun j => if j = i then a else b j
  have hB (j) (hj : j ∈ i :: t) : Lists (block G r j) (B j) := by
    unfold B
    split
    · subst j; exact ha
    exact hb j hj
  refine ⟨iso,n,hn,assemble (thirdInv iso n) hr hl (hd t hl) he hB hR
    ⟨dR,hp,separate hl hB hR,i,t,rfl,by simpa [B] using hs,?_⟩⟩
  intro j hj
  have ne : j ≠ i := by rintro rfl; exact (List.nodup_cons.mp hl.1).1 hj
  simpa [B,ne] using sb j (List.mem_cons_of_mem _ hj)

end B21

theorem phase3_no_k2 (p1 : Phase1) (p2 : Phase2) (p3 : Phase3) (G : Graph)
    (r : V) (hr : r ∈ G.low 5) : (G.red r ∩ G.low 5).card ≠ 1 := by
  intro hk
  obtain ⟨iso,n,hn,h⟩ := thirdLeaf p1 p2 hr hk
  obtain ⟨a,b,c,d,e,f⟩ := p3
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> cases iso
  · exact d h
  · exact a h
  · exact e h
  · exact b h
  · exact f h
  exact c h

namespace B21

variable {G : Graph} {r : V}

private theorem lastRest (all : ∀ x ∈ G.low 5, (G.red x ∩ G.low 5).card = 2)
    (hr : r ∈ G.low 5) : ∃ R, Lists (rest G r) R ∧ Degrees G 3 R ∧ triangle G (R.take 3) := by
  let S := rest G r ∩ G.low 5
  have count := lowPartition hr
  change S.card + _ = _ at count
  rw [all r hr] at count
  obtain ⟨_,he,hb⟩ := lowSizes G
  have := Nat.even_iff.mp he
  have eq (x) (hx : x ∈ S) : insert x (G.red x ∩ G.low 5) = S := by
    refine eq_of_subset_of_card_le (insert_subset hx (lowClosed hr hx)) ?_
    rw [card_insert_of_notMem (by simp [G.loopless]),all x (mem_inter.mp hx).2]
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have size : S.card = 3 := by
    rw [← eq x hx,card_insert_of_notMem (by simp [G.loopless]),all x (mem_inter.mp hx).2]
  obtain ⟨R,hR,dR,h⟩ := addHigh (G := G) (S := rest G r) (listing S) size
  refine ⟨R,hR,dR,?_⟩
  rw [h]
  intro a ha b hb' ne
  have u := mem_toList.mp hb'
  rw [← eq a (mem_toList.mp ha)] at u
  exact (mem_inter.mp ((mem_insert.mp u).resolve_left ne.symm)).1

private theorem lastLeaf (all : ∀ x ∈ G.low 5, (G.red x ∩ G.low 5).card = 2)
    (hr : r ∈ G.low 5) :
    ∃ m, (m = 1 ∨ m = 2) ∧ ∃ H, Leaf H 2 false m lastPhase := by
  obtain ⟨i,j,ne,h⟩ := card_eq_two.mp (all r hr)
  obtain ⟨hi,li⟩ := mem_inter.mp (show i ∈ G.red r ∩ G.low 5 by simp [h])
  obtain ⟨hj,lj⟩ := mem_inter.mp (show j ∈ G.red r ∩ G.low 5 by simp [h])
  have e := lowLink li lj ne (G.symm.mp hi) (G.symm.mp hj)
  obtain ⟨m,t,hm,hl,he⟩ := pairedRow hi hj e
  have hd : Degrees G 2 (i :: j :: t) := by
    refine ⟨?_,?_,by simp⟩
    · simp [G.mem_low.mp li,G.mem_low.mp lj,C4BookGraph.deg]
    intro x hx
    apply high
    intro lx
    have a : x ∈ G.red r ∩ G.low 5 :=
      mem_inter.mpr ⟨hl.mem.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),lx⟩
    rw [h,mem_insert,mem_singleton] at a
    obtain ⟨ni,nt⟩ := List.nodup_cons.mp hl.1
    rcases a with rfl | rfl
    · exact ni (List.mem_cons_of_mem _ hx)
    exact (List.nodup_cons.mp nt).1 hx
  obtain ⟨R,hR,dR,tri⟩ := lastRest all hr
  obtain ⟨b,hb,hs⟩ := allBlocks hl hR
  have bound := (neighborhood G r).bound
  rw [G.mem_low.mp hr] at bound
  exact ⟨m+1,by omega,assemble lastInv hr hl hd he hb hR ⟨dR,tri,separate hl hb hR,hs⟩⟩

end B21

theorem c4_b21_n32_exhaustive_15_case_reduction
    (p1 : Phase1) (p2 : Phase2) (p3 : Phase3) (p4 : Phase4) :
    C4BookGraph 32 21 → False := by
  intro G
  have all (r) (hr : r ∈ G.low 5) : (G.red r ∩ G.low 5).card = 2 := by
    have := phase1_no_k1 p1 G r hr
    have := phase3_no_k2 p1 p2 p3 G r hr
    have := (c4_b21_n32_exact_reduction G).2.2.2.2.2 r hr
    omega
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (G.low 5).card from
    lt_of_lt_of_le (by decide : 0 < 2) (lowSizes G).1)
  obtain ⟨m,hm,h⟩ := lastLeaf all hr
  rcases hm with rfl | rfl
  · exact p4.1 h
  exact p4.2 h

theorem r_c4_b21_eq_32_of_15_cases
    (p1 : Phase1) (p2 : Phase2) (p3 : Phase3) (p4 : Phase4) : IsExactC4Book 21 32 :=
  ⟨r_c4_book_prime_power_frs7_ge 5 1 (by decide) (by decide) (by decide),
    c4_b21_n32_exhaustive_15_case_reduction p1 p2 p3 p4⟩
