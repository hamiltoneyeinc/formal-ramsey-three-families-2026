import ClassicalCopyLifts

open Finset Copies

variable {n k : ℕ}

namespace Pentagon

/-- Each of the two blocks has three cyclic positions. -/
def layer (t : Fin 2) (r : Fin 3) : Fin 6 := ⟨3 * t.val + r.val, by omega⟩

def merged (G : CliqueGraph n 3 k) (u v : V 6 n) : Bool :=
  G.red u.2 v.2 || edge six u v

def Bad (G : CliqueGraph n 3 k) (a b c d e : Fin n) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ d < e ∧
  G.red a c ∧ G.red a d ∧ G.red b d ∧ G.red b e ∧ G.red c e

/-- Addition in the position coordinate is modulo three. -/
def Hits (G : CliqueGraph n 3 k) (H : Finset (V 3 n)) : Prop :=
  ∀ a b c d e, Bad G a b c d e → ∀ r : Fin 3,
    (r,a) ∈ H ∨ (r+1,b) ∈ H ∨ (r+2,c) ∈ H ∨ (r,d) ∈ H ∨ (r+1,e) ∈ H

private theorem edge_symm (x y : V 6 n) : edge six x y = edge six y x := by
  unfold edge
  rcases lt_trichotomy x.2 y.2 with h|h|h
  · simp [h, not_lt.mpr h.le]
  · simp [h, six.symm x.1 y.1]
  · simp [h, not_lt.mpr h.le]

private theorem triangle (G : CliqueGraph n 3 k) (x y z : Fin n)
    (a : G.red x y) (b : G.red x z) (c : G.red y z) : False := by
  have ne : ∀ u v, G.red u v → u ≠ v := by
    rintro u _ h rfl
    simp [G.loopless] at h
  apply G.noRed {x,y,z} (by simp [ne x y a, ne x z b, ne y z c])
  simp [a, b, c, (G.symm y x).trans a, (G.symm z x).trans b, (G.symm z y).trans c]

private theorem noTriangle (x y z : V 6 n)
    (a : edge six x y) (b : edge six x z) (c : edge six y z) : False := by
  have sorted (u v w : V 6 n) (h : u.2 ≤ v.2) (g : v.2 ≤ w.2)
      (r : edge six u v) (s : edge six u w) (t : edge six v w) : False := by
    obtain ⟨s₀,s₁,s₂,s₃⟩ := six.free u.1 v.1 w.1
    simp only [edge, not_lt.mpr h, not_lt.mpr g, not_lt.mpr (h.trans g), if_false] at r s t
    rcases h.eq_or_lt with h|h <;> rcases g.eq_or_lt with g|g
    · simp only [h, g, lt_self_iff_false, if_false] at r s t
      exact s₀ r t s
    · rw [if_neg (not_lt.mpr h.ge)] at r
      rw [if_pos g] at t
      rw [if_pos (h.trans_lt g)] at s
      exact s₁ r t s
    · rw [if_pos h] at r
      rw [if_neg (not_lt.mpr g.ge)] at t
      rw [if_pos (h.trans_eq g)] at s
      exact s₂ r t s
    · rw [if_pos h] at r
      rw [if_pos g] at t
      rw [if_pos (h.trans g)] at s
      exact s₃ r t s
  have a' := (edge_symm y x).trans a
  have b' := (edge_symm z x).trans b
  have c' := (edge_symm z y).trans c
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

/-- Two occurrences of the same label would force the three remaining
labels into its old neighbourhood, hence a triangle of new edges. -/
private theorem distinct (G : CliqueGraph n 3 k) (S : Finset (V 6 n)) (hs : S.card = 5)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → merged G x y) :
    Set.InjOn Prod.snd (S : Set (V 6 n)) := by
  intro u hu v hv e
  change u.2 = v.2 at e
  by_contra d
  have uv := h u hu v hv d
  simp only [merged, e, G.loopless, Bool.false_or] at uv
  let T := (S.erase u).erase v
  have ht : T.card = 3 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm d,hv⟩), card_erase_of_mem hu, hs]
  have old (x : V 6 n) (hx : x ∈ T) : G.red u.2 x.2 := by
    obtain ⟨xv,hx⟩ := mem_erase.mp hx
    obtain ⟨xu,hx⟩ := mem_erase.mp hx
    have a := h u hu x hx xu.symm
    have b := h v hv x hx xv.symm
    by_contra! p
    simp [merged, ← e, p] at a b
    exact noTriangle u v x uv a b
  have fresh (x : V 6 n) (hx : x ∈ T) (y : V 6 n) (hy : y ∈ T)
      (xy : x ≠ y) : edge six x y := by
    have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    rcases Bool.or_eq_true_iff.mp (h x (sub hx) y (sub hy) xy) with r|r
    · exact (triangle G _ _ _ (old x hx) (old y hy) r).elim
    exact r
  obtain ⟨x,y,z,xy,xz,yz,he⟩ := card_eq_three.mp ht
  have hx : x ∈ T := by simp [he]
  have hy : y ∈ T := by simp [he]
  have hz : z ∈ T := by simp [he]
  exact noTriangle x y z (fresh x hx y hy xy) (fresh x hx z hz xz) (fresh y hy z hz yz)

private def covered (i j k : Fin 6) : Bool :=
  six.arc i j || six.arc i k || six.arc j k

/-- Every triple needs a new edge. Check the first four labels before
extending by a fifth, and record which pairs still need old edges. -/
private theorem rotations : ∀ a b c d : Fin 6,
    (covered a b c && covered a b d && covered a c d && covered b c d) →
    ∀ e : Fin 6, (covered a b e && covered a c e && covered a d e &&
      covered b c e && covered b d e && covered c d e) →
    a = layer (block a) (pos a) ∧ b = layer (block a) (pos a + 1) ∧
    c = layer (block a) (pos a + 2) ∧ d = a ∧ e = b ∧
    (six.arc a c || six.arc a d || six.arc b d || six.arc b e || six.arc c e) = false := by
  decide +kernel

end Pentagon

open Pentagon

theorem red_k5_implies_bad_pentagon_rotation (G : CliqueGraph n 3 k)
    (S : Finset (V 6 n)) (hs : S.card = 5)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → merged G x y) :
    ∃ a b c d e, Bad G a b c d e ∧ ∃ (t : Fin 2) (r : Fin 3),
      (layer t r,a) ∈ S ∧ (layer t (r+1),b) ∈ S ∧ (layer t (r+2),c) ∈ S ∧
      (layer t r,d) ∈ S ∧ (layer t (r+1),e) ∈ S := by
  let B := S.image Prod.snd
  have hb : B.card = 5 := (card_image_iff.mpr (distinct G S hs h)).trans hs
  let f := B.orderEmbOfFin hb
  have lift (i : Fin 5) : ∃ a : Fin 6, (a, f i) ∈ S := by
    obtain ⟨⟨a,x⟩,ha,r⟩ := mem_image.mp (B.orderEmbOfFin_mem hb i)
    exact ⟨a,by rw [← show x = f i from r]; exact ha⟩
  choose g hg using lift
  have pair (i j : Fin 5) (lt : i < j) : G.red (f i) (f j) || six.arc (g i) (g j) := by
    have m := f.strictMono lt
    have p := h _ (hg i) _ (hg j) (fun q => m.ne (congrArg Prod.snd q))
    simpa [merged, edge, m] using p
  have triple (i j t : Fin 5) (ij : i < j) (jt : j < t) : covered (g i) (g j) (g t) := by
    by_contra! bad
    simp [covered] at bad
    obtain ⟨⟨p,q⟩,r⟩ := bad
    exact triangle G _ _ _ (by simpa [p] using pair i j ij)
      (by simpa [q] using pair i t (ij.trans jt)) (by simpa [r] using pair j t jt)
  obtain ⟨a,b,c,d,e,missing⟩ := rotations (g 0) (g 1) (g 2) (g 3) (by
    simp only [Bool.and_eq_true]
    repeat' first | constructor | exact triple _ _ _ (by decide) (by decide)) (g 4) (by
    simp only [Bool.and_eq_true]
    repeat' first | constructor | exact triple _ _ _ (by decide) (by decide))
  simp only [Bool.or_eq_false_iff] at missing
  obtain ⟨⟨⟨⟨ac,ad⟩,bd⟩,be⟩,ce⟩ := missing
  refine ⟨f 0,f 1,f 2,f 3,f 4,?_,block (g 0),pos (g 0),?_,?_,?_,?_,?_⟩
  · refine ⟨f.strictMono (by decide),f.strictMono (by decide),f.strictMono (by decide),
      f.strictMono (by decide),?_,?_,?_,?_,?_⟩
    · simpa [ac] using pair 0 2 (by decide)
    · simpa [ad] using pair 0 3 (by decide)
    · simpa [bd] using pair 1 3 (by decide)
    · simpa [be] using pair 1 4 (by decide)
    · simpa [ce] using pair 2 4 (by decide)
  · rw [← a]; exact hg 0
  · rw [← b]; exact hg 1
  · rw [← c]; exact hg 2
  · rw [← a, ← d]; exact hg 3
  · rw [← b, ← e]; exact hg 4

private theorem mapClique {α : Type} (G : CliqueGraph n 3 k)
    (f : α ↪ V 6 n) (S : Finset α) {color : Bool}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → merged G (f x) (f y) = color) :
    ∀ x ∈ S.map f, ∀ y ∈ S.map f, x ≠ y → merged G x y = color := by
  intro x hx y hy d
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  exact h u hu v hv (fun e => d (congrArg f e))

/-- Each label in a blue clique occupies one block. For two labels in
the same block, shifting the earlier positions by one makes them disjoint. -/
private theorem blueBound (G : CliqueGraph n 3 k) (hk : 4 ≤ k)
    (T : Finset (V 6 n))
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → merged G x y = false) : T.card < k + 3 := by
  let B := T.image Prod.snd
  have small : B.card < k := by
    by_contra! hle
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hle
    apply G.noBlue A hc
    intro x hx y hy d
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (ha hx)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (ha hy)
    exact (Bool.or_eq_false_iff.mp (h u hu v hv (fun e => d (congrArg Prod.snd e)))).1
  let L := fun x => T.filter (fun v => v.2 = x)
  let f := fun x => (L x).card
  let p := fun v : V 6 n => pos v.1
  have blocks (x : Fin n) : ∃ t, ∀ v ∈ L x, block v.1 = t := by
    by_cases hx : (L x).Nonempty
    · obtain ⟨u,hu⟩ := hx
      refine ⟨block u.1, fun v hv => ?_⟩
      by_cases d : v = u
      · rw [d]
      obtain ⟨hu,eu⟩ := mem_filter.mp hu
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      have := (Bool.or_eq_false_iff.mp (h v hv u hu d)).2
      simpa [edge, eu, ev, six] using this
    exact ⟨0,fun v hv => (hx ⟨v,hv⟩).elim⟩
  choose b hb using blocks
  have inj (x : Fin n) : Set.InjOn p (L x : Set (V 6 n)) := by
    intro u hu v hv eq
    have unique : ∀ i j, block i = block j → pos i = pos j → i = j := by decide
    exact Prod.ext (unique _ _ ((hb x u hu).trans (hb x v hv).symm) eq)
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have cap (A : Finset (Fin 3)) : A.card ≤ 3 := by simpa using card_le_univ A
  have size (x) : f x ≤ 3 := by
    have q := cap ((L x).image p)
    rwa [card_image_iff.mpr (inj x)] at q
  have across (x y) (lt : x < y) (e : b x = b y) : f x + f y ≤ 3 := by
    let shift : Fin 3 → Fin 3 := fun i => i + 1
    have mono : Function.Injective shift := by
      intro i j
      exact (show ∀ i j : Fin 3, i + 1 = j + 1 → i = j by decide) i j
    have dis : Disjoint (((L x).image p).image shift) ((L y).image p) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      obtain ⟨v,hv,r⟩ := mem_image.mp hz'
      have uv : u.2 < v.2 := by rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; exact lt
      have q := (Bool.or_eq_false_iff.mp (h u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
        (fun a => uv.ne (congrArg Prod.snd a)))).2
      change pos v.1 = pos u.1 + 1 at r
      simp [edge, uv, six, hb x u hu, hb y v hv, e, r] at q
    have q := cap ((((L x).image p).image shift) ∪ ((L y).image p))
    rwa [card_union_of_disjoint dis, card_image_of_injective _ mono,
      card_image_iff.mpr (inj x), card_image_iff.mpr (inj y)] at q
  have same (x y) (d : x ≠ y) (e : b x = b y) : f x + f y ≤ 3 := by
    rcases lt_or_gt_of_ne d with lt|lt
    · exact across x y lt e
    rw [add_comm]
    exact across y x lt e.symm
  -- At most one repeated label per block. Two full blocks leave no other labels.
  let D := B.filter (fun x => 1 < f x)
  let E := B.filter (fun x => 2 < f x)
  have lim : D.card ≤ 2 := by
    have u : Set.InjOn b (D : Set (Fin n)) := by
      intro x hx y hy e
      have p₁ := (mem_filter.mp hx).2
      have p₂ := (mem_filter.mp hy).2
      by_contra d
      have := same x y d e
      omega
    simpa [card_image_iff.mpr u] using card_le_univ (D.image b)
  have total : T.card ≤ B.card + D.card + E.card := by
    calc
      T.card = ∑ x ∈ B, f x := card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun _ hx => mem_image_of_mem _ hx)
      _ ≤ ∑ x ∈ B, (1 + (if 1 < f x then 1 else 0) + (if 2 < f x then 1 else 0) : ℕ) := by
        refine sum_le_sum fun x _ => ?_
        have := size x
        split_ifs <;> omega
      _ = _ := by simp [D, E, sum_add_distrib, sum_boole]
  by_cases he : 1 < E.card
  · obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp he
    have p₁ := (mem_filter.mp hx).2
    have p₂ := (mem_filter.mp hy).2
    have ne : b x ≠ b y := fun w => by have := same x y d w; omega
    have sub : B ⊆ {x,y} := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      have t : 0 < f v.2 := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
      simp only [mem_insert, mem_singleton]
      by_contra! r
      rcases show b v.2 = b x ∨ b v.2 = b y by omega with w|w
      · have := same v.2 x r.1 w
        omega
      have := same v.2 y r.2 w
      omega
    have ub := (card_le_card sub).trans card_le_two
    have ue : E.card ≤ B.card := card_le_card (filter_subset _ _)
    omega
  omega

theorem blue_clique_bound_induced {α : Type} (G : CliqueGraph n 3 k) (hk : 4 ≤ k)
    (f : α ↪ V 6 n) (S : Finset α)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → merged G (f x) (f y) = false) :
    S.card < k + 3 := by
  simpa only [card_map] using blueBound G hk (S.map f) (mapClique G f S h)

namespace Pentagon

def survivors (H : Finset (V 3 n)) : Finset (V 6 n) :=
  univ.filter (fun v => (pos v.1, v.2) ∉ H)

private theorem pos_layer : ∀ t r, pos (layer t r) = r := by decide

theorem survivors_card (H : Finset (V 3 n)) :
    (survivors H).card = 6 * n - 2 * H.card := by
  have inv : ∀ i, layer (block i) (pos i) = i := by decide
  have left : ∀ t r, block (layer t r) = t := by decide
  calc
    _ = #((univ : Finset (Fin 2)) ×ˢ Hᶜ) := by
      refine card_bij (fun v _ => (block v.1, pos v.1, v.2)) ?_ ?_ ?_
      · intro v hv
        exact mem_product.mpr ⟨mem_univ _, mem_compl.mpr (mem_filter.mp hv).2⟩
      · intro u _ v _ e
        obtain ⟨a,b,c⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
        exact Prod.ext (by rw [← inv u.1, a, b, inv]) c
      · rintro ⟨t,r,x⟩ h
        have hx := mem_compl.mp (mem_product.mp h).2
        refine ⟨(layer t r,x), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa only [pos_layer] using hx
        · simp only [left, pos_layer]
    _ = _ := by
      rw [card_product, card_fin, card_compl, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      omega

end Pentagon

theorem r_5_k_add_3_pentagon_deletion (n k : ℕ) (hk : 4 ≤ k) (G : CliqueGraph n 3 k)
    (H : Finset (Fin 3 × Fin n)) (hit : Hits G H) :
    Nonempty (CliqueGraph (6 * n - 2 * H.card) 5 (k + 3)) := by
  let e := (equivFinOfCardEq (survivors_card H)).symm
  let f : Fin (6 * n - 2 * H.card) ↪ V 6 n :=
    e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨{ red := fun u v => merged G (f u) (f v)
            loopless := fun u => by simp [merged, edge, G.loopless, six.diag]
            symm := fun u v => by unfold merged; rw [G.symm, edge_symm]
            noRed := ?_
            noBlue := ?_ }⟩
  · intro S hs red
    obtain ⟨a,b,c,d,z,bad,t,r,ha,hb,hc,hd,hz⟩ :=
      red_k5_implies_bad_pentagon_rotation G (S.map f) ((card_map f).trans hs)
        (mapClique G f S red)
    have kept (i : Fin 3) (x : Fin n) (hx : (layer t i,x) ∈ S.map f) : (i,x) ∉ H := by
      obtain ⟨u,_,hu⟩ := mem_map.mp hx
      have m : f u ∈ survivors H := (e u).property
      rw [hu] at m
      simpa [survivors, pos_layer] using m
    rcases hit a b c d z bad r with h|h|h|h|h
    · exact kept _ _ ha h
    · exact kept _ _ hb h
    · exact kept _ _ hc h
    · exact kept _ _ hd h
    · exact kept _ _ hz h
  · intro S hs blue
    exact (ne_of_lt (blue_clique_bound_induced G hk f S blue)) hs

namespace Pentagon.Control

def red (x y : Fin 11) : Bool :=
  Nat.testBit (([1050,677,338,321,677,1298,1036,1298,684,1298,737] : List ℕ)[x.val]'x.isLt) y.val

def holes : Finset (V 3 11) :=
  univ.filter (fun v => Nat.testBit 131401 (v.1.val * 11 + v.2.val))

theorem holes_card : holes.card = 5 := by decide +kernel

/-- Extend an increasing independent sequence only while all pairs are blue. -/
private theorem noSix : ∀ a b : Fin 11, a < b → red a b = false →
    ∀ c : Fin 11, b < c → (red a c || red b c) = false →
    ∀ d : Fin 11, c < d → (red a d || red b d || red c d) = false →
    ∀ e : Fin 11, d < e → (red a e || red b e || red c e || red d e) = false →
    ∀ f : Fin 11, e < f → (red a f || red b f || red c f || red d f || red e f) := by
  decide +kernel

def base : CliqueGraph 11 3 6 where
  red := red
  loopless := by decide +kernel
  symm := by decide +kernel
  noRed := by
    have cert : ∀ a b c, red a b → red a c → red b c → False := by decide +kernel
    intro S hs h
    let f := S.orderEmbOfFin hs
    have pair (i j : Fin 3) (ne : i ≠ j) : red (f i) (f j) :=
      h _ (S.orderEmbOfFin_mem hs i) _ (S.orderEmbOfFin_mem hs j) (f.injective.ne ne)
    exact cert _ _ _ (pair 0 1 (by decide)) (pair 0 2 (by decide)) (pair 1 2 (by decide))
  noBlue := by
    intro S hs h
    let f := S.orderEmbOfFin hs
    have pair (i j : Fin 6) (ne : i ≠ j) : red (f i) (f j) = false :=
      h _ (S.orderEmbOfFin_mem hs i) _ (S.orderEmbOfFin_mem hs j) (f.injective.ne ne)
    have last := noSix (f 0) (f 1) (f.strictMono (by decide)) (pair 0 1 (by decide))
      (f 2) (f.strictMono (by decide)) (by simp [pair])
      (f 3) (f.strictMono (by decide)) (by simp [pair])
      (f 4) (f.strictMono (by decide)) (by simp [pair])
      (f 5) (f.strictMono (by decide))
    simp [pair] at last

theorem independent_five : ∃ T : Finset (Fin 11), T.card = 5 ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → base.red x y = false := by
  refine ⟨{0,2,5,7,9}, ?_⟩
  decide +kernel

theorem hits : Hits base holes := by
  have cert : ∀ a b : Fin 11, a < b → ∀ c : Fin 11, b < c → red a c →
      ∀ d : Fin 11, c < d → (red a d && red b d) →
      ∀ e : Fin 11, d < e → (red b e && red c e) → ∀ r : Fin 3,
      (r,a) ∈ holes ∨ (r+1,b) ∈ holes ∨ (r+2,c) ∈ holes ∨
      (r,d) ∈ holes ∨ (r+1,e) ∈ holes := by
    simp only [holes, mem_filter, mem_univ, true_and]
    decide +kernel
  rintro a b c d e ⟨ab,bc,cd,de,ac,ad,bd,be,ce⟩
  exact cert a b ab c bc ac d cd (Bool.and_eq_true_iff.mpr ⟨ad,bd⟩)
    e de (Bool.and_eq_true_iff.mpr ⟨be,ce⟩)

end Pentagon.Control

open Pentagon.Control in
theorem pentagon_deletion_11v_56v_control : Nonempty (CliqueGraph 56 5 9) := by
  have h := r_5_k_add_3_pentagon_deletion 11 6 (by decide) base holes hits
  rw [holes_card] at h
  exact h
