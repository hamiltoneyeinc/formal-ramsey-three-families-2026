import C4OddPolarityDeletionsAndExact

/-!
# Quadrilaterals versus books at prime-power orders

For q congruent to three modulo four, the line at infinity in standard
orthogonal coordinates misses the conic. Conjugation on that line preserves
internal points. Deleting its pole and any collection of internal pairs
leaves minimum degree at least q.
-/

open Finset OrthogonalPolarity OddFRS PolarityDeletion

namespace PolarityDeletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {f : (K × K × K) ≃ₗ[K] (K × K × K)} {p u v : Vertex K} {a b : K}

/-- Homogeneous coordinates relative to a linear change of basis. -/
def Represents (f : (K × K × K) ≃ₗ[K] (K × K × K)) (u : Vertex K) (w : K × K × K) :=
  ∃ c : K, c ≠ 0 ∧ w = c • f (coords u)

omit [Fintype K] [DecidableEq K] in
private theorem normalized (u : Vertex K) : Represents f u (f (coords u)) :=
  ⟨1, one_ne_zero, (one_smul _ _).symm⟩

omit [Fintype K] [DecidableEq K] in
private theorem Represents.ne_zero {w : K × K × K} (h : Represents f u w) : w ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  apply smul_ne_zero hc
  rw [f.map_ne_zero_iff]
  rcases u with _ | (⟨x,y⟩ | z) <;> simp [coords, Prod.ext_iff]

omit [Fintype K] [DecidableEq K] in
private theorem represent (f : (K × K × K) ≃ₗ[K] (K × K × K)) {w : K × K × K}
    (hw : w ≠ 0) : ∃ u, Represents f u w := by
  obtain ⟨⟨x,y,z⟩,rfl⟩ := f.surjective w
  rw [f.map_ne_zero_iff] at hw
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      exact ⟨none,z,by simpa [Prod.ext_iff] using hw,by simp [← map_smul, coords]⟩
    exact ⟨some (.inr (z/y)),y,hy,by simp [← map_smul, coords, mul_div_cancel₀ _ hy]⟩
  exact ⟨some (.inl (y/x,z/x)),x,hx,by simp [← map_smul, coords, mul_div_cancel₀ _ hx]⟩

omit [DecidableEq K] in
private theorem char_odd (h3 : Fintype.card K % 4 = 3) : ringChar K ≠ 2 :=
  fun h => by have := FiniteField.even_card_of_char_two h; omega

omit [DecidableEq K] in
private theorem neg_square (h3 : Fintype.card K % 4 = 3) {d : K} (hd : d ≠ 0) :
    IsSquare (-d) ↔ ¬ IsSquare d := by
  have hc := char_odd h3
  have odd : Odd (Fintype.card K / 2) := Nat.odd_iff.mpr (by omega)
  have ne : (-1 : K) ≠ 1 := fun h => Ring.two_ne_zero hc (by linear_combination -h)
  rw [FiniteField.isSquare_iff hc (neg_ne_zero.mpr hd), odd.neg_pow,
    FiniteField.isSquare_iff hc hd]
  rcases FiniteField.pow_dichotomy hc hd with h | h <;> simp [h,ne]

omit [DecidableEq K] in
theorem external_nonsquare (h3 : Fintype.card K % 4 = 3) : ¬ IsSquare (-1 : K) := by
  rw [neg_square h3 one_ne_zero]
  exact not_not.mpr ⟨1,by simp⟩

omit [DecidableEq K] in
private theorem anisotropic (h3 : Fintype.card K % 4 = 3) (h : a^2 + b^2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  exfalso
  apply external_nonsquare h3
  refine ⟨a/b, ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hb)]
  linear_combination -h

/-- Standard orthogonal coordinates with a distinguished pole [0:0:1]. -/
theorem external_coordinates (h3 : Fintype.card K % 4 = 3) :
    ∃ (g : (K × K × K) ≃ₗ[K] (K × K × K)) (p : Vertex K),
      (∀ x y : Vertex K, y ∈ polar x ↔ dot (g (coords x)) (g (coords y)) = 0) ∧
      Represents g p (0,0,1) := by
  obtain ⟨g,hg⟩ := standard_dot (Ring.two_ne_zero (char_odd h3))
  obtain ⟨p,hp⟩ := represent g (w := (0,0,1)) (by simp [Prod.ext_iff])
  exact ⟨g,p,hg,hp⟩

variable (ortho : ∀ x y : Vertex K, y ∈ polar x ↔ dot (f (coords x)) (f (coords y)) = 0)
include ortho

private theorem incidence {s t : K × K × K} (hu : Represents f u s) (hv : Represents f v t) :
    v ∈ polar u ↔ dot s t = 0 := by
  obtain ⟨c,hc,rfl⟩ := hu
  obtain ⟨d,hd,rfl⟩ := hv
  have scale (x y : K × K × K) : dot (c • x) (d • y) = c*d * dot x y := by
    simp [dot]
    ring
  rw [scale, mul_eq_zero, or_iff_right (mul_ne_zero hc hd), ortho]

private theorem on_line (hp : Represents f p (0,0,1)) (hu : u ∈ polar p) :
    ∃ a b : K, Represents f u (a,b,0) := by
  have h := normalized (f := f) u
  generalize f (coords u) = w at h
  obtain ⟨x,y,z⟩ := w
  have hz := (incidence ortho hp h).mp hu
  simp [dot] at hz
  exact ⟨x,y,hz ▸ h⟩

/-- The polar of [0:0:1] is the external line z = 0. -/
theorem external_line (h3 : Fintype.card K % 4 = 3) (hp : Represents f p (0,0,1)) :
    p ∉ polar p ∧ (polar p).card = Fintype.card K + 1 ∧ polar p ∩ conic K = ∅ ∧
    ∀ x, x ∈ polar p ↔ ∃ a b : K, Represents f x (a,b,0) := by
  refine ⟨by simp [incidence ortho hp hp, dot], polar_card p, ?_, ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hl,ha⟩ := mem_inter.mp hx
    obtain ⟨s,t,h⟩ := on_line ortho hp hl
    have e := (incidence ortho h h).mp (mem_conic.mp ha)
    obtain ⟨rfl,rfl⟩ := anisotropic h3 (a := s) (b := t) (by simpa [dot,sq] using e)
    exact h.ne_zero rfl
  · intro x
    refine ⟨on_line ortho hp, ?_⟩
    rintro ⟨s,t,h⟩
    simp [incidence ortho hp h, dot]

/-- The polar through an internal point misses the conic. Every other
point of the external line has two distinct absolute neighbors. -/
theorem external_cut (h3 : Fintype.card K % 4 = 3) (hu : Represents f u (a,b,0)) :
    a^2 + b^2 ≠ 0 ∧ (polar u ∩ conic K = ∅ ↔ IsSquare (a^2 + b^2)) ∧
    (polar u ∩ conic K ≠ ∅ → (polar u ∩ conic K).card = 2) := by
  have hn : a^2 + b^2 ≠ 0 := by
    intro e
    obtain ⟨rfl,rfl⟩ := anisotropic h3 e
    exact hu.ne_zero rfl
  have h2 := Ring.two_ne_zero (char_odd h3)
  have miss (hs : IsSquare (a^2 + b^2)) : polar u ∩ conic K = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := normalized (f := f) w
    generalize f (coords w) = t at h
    obtain ⟨x,y,z⟩ := t
    obtain ⟨hl,ha⟩ := mem_inter.mp hw
    have e := (incidence ortho hu h).mp hl
    have g := (incidence ortho h h).mp (mem_conic.mp ha)
    simp only [dot,zero_mul,add_zero,← sq] at e g
    have hz : z ≠ 0 := by
      rintro rfl
      obtain ⟨rfl,rfl⟩ := anisotropic h3 (a := x) (b := y) (by simpa using g)
      exact h.ne_zero rfl
    apply (neg_square h3 hn).mp _ hs
    refine ⟨(a*y-b*x)/z, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hz)]
    linear_combination (a*x+b*y)*e - (a^2+b^2)*g
  have hit (hs : ¬ IsSquare (a^2 + b^2)) : (polar u ∩ conic K).card = 2 := by
    obtain ⟨t,ht⟩ := (neg_square h3 hn).mpr hs
    have ht' : t ≠ 0 := by rintro rfl; exact hn (by linear_combination -ht)
    obtain ⟨x,hx⟩ := represent f (w := (-b,a,t)) (by simp [Prod.ext_iff,ht'])
    obtain ⟨y,hy⟩ := represent f (w := (-b,a,-t)) (by simp [Prod.ext_iff,ht'])
    have point {w : Vertex K} {s : K} (h : Represents f w (-b,a,s)) (he : s^2 = t^2) :
        w ∈ polar u ∩ conic K := by
      rw [mem_inter,mem_conic,incidence ortho hu h,incidence ortho h h]
      simp only [dot]
      constructor
      · ring
      · linear_combination he - ht
    have ax := point hx rfl
    have ay := point hy (neg_sq t)
    have ne : x ≠ y := by
      intro eq
      have e := (incidence ortho hx hy).mp (eq ▸ mem_conic.mp (mem_inter.mp ax).2)
      simp only [dot] at e
      exact mul_ne_zero h2 hn (by linear_combination e - ht)
    exact le_antisymm (conic_cut h2 u) (one_lt_card.mpr ⟨x,ax,y,ay,ne⟩)
  refine ⟨hn, ⟨fun h => by_contra fun hs => ?_, miss⟩, fun h => hit (mt miss h)⟩
  have := hit hs
  simp [h] at this

/-- A quarter turn gives the unique conjugate on the line. The two
singleton intersections express the involution in both directions. -/
theorem external_conjugate (h3 : Fintype.card K % 4 = 3) (hp : Represents f p (0,0,1))
    (hu : Represents f u (a,b,0)) :
    ∃ v, Represents f v (-b,a,0) ∧ v ≠ u ∧ polar u ∩ polar p = {v} ∧
      polar v ∩ polar p = {u} ∧ (polar u ∩ conic K = ∅ ↔ polar v ∩ conic K = ∅) := by
  obtain ⟨hn,iu,_⟩ := external_cut ortho h3 hu
  obtain ⟨v,hv⟩ := represent f (w := (-b,a,0)) (by
    intro e
    have hb : -b = 0 := congrArg Prod.fst e
    have ha : a = 0 := congrArg (fun w => w.2.1) e
    exact hn (by rw [ha,neg_eq_zero.mp hb]; simp))
  have up : u ∈ polar p := by simp [incidence ortho hp hu,dot]
  have vp : v ∈ polar p := by simp [incidence ortho hp hv,dot]
  have vu : v ∈ polar u := by rw [incidence ortho hu hv]; unfold dot; ring
  obtain ⟨off,_,empty,_⟩ := external_line ortho h3 hp
  have single {x y : Vertex K} (hx : x ∈ polar p) (hy : y ∈ polar p) (he : y ∈ polar x) :
      polar x ∩ polar p = {y} := by
    have ne : x ≠ p := by rintro rfl; contradiction
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨he,hy⟩))
      (by rw [meet ne,card_singleton])).symm
  refine ⟨v,hv,?_,single up vp vu,single vp up (reciprocity.mp vu),?_⟩
  · rintro rfl
    exact (eq_empty_iff_forall_notMem.mp empty v) (mem_inter.mpr ⟨up,mem_conic.mpr vu⟩)
  · rw [iu, (external_cut ortho h3 hv).2.1, neg_sq, add_comm]

/-- The internal points of the polar of p. -/
def internalPoints (p : Vertex K) :=
  (polar p).filter fun x => polar x ∩ conic K = ∅

/-- Counting incidences with the conic gives exactly half the line.
Each absolute point contributes one incidence, each external point two. -/
theorem external_internal_count (h3 : Fintype.card K % 4 = 3)
    (hp : Represents f p (0,0,1)) :
    (internalPoints p).card = (Fintype.card K + 1) / 2 := by
  have count (x : Vertex K) (S : Finset (Vertex K)) :
      (polar x ∩ S).card = ∑ y ∈ S, if y ∈ polar x then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
  have exchange : ∑ x ∈ polar p, (polar x ∩ conic K).card =
      ∑ y ∈ conic K, (polar y ∩ polar p).card := by
    simp_rw [count]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr reciprocity rfl rfl
  have off := (external_line ortho h3 hp).1
  have one (y) (hy : y ∈ conic K) : (polar y ∩ polar p).card = 1 :=
    meet (by rintro rfl; exact off (mem_conic.mp hy))
  let E := (polar p).filter fun x => polar x ∩ conic K ≠ ∅
  have two (x) (hx : x ∈ E) : (polar x ∩ conic K).card = 2 := by
    obtain ⟨hl,he⟩ := mem_filter.mp hx
    obtain ⟨_,_,h⟩ := on_line ortho hp hl
    exact (external_cut ortho h3 h).2.2 he
  have hits : E.card * 2 = Fintype.card K + 1 := by
    rw [← sum_const_nat two, ← conic_card (Ring.two_ne_zero (char_odd h3)),
      ← Nat.mul_one (conic K).card, ← sum_const_nat one, ← exchange]
    unfold E
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split
    · rfl
    · rename_i h
      rw [not_not.mp h,card_empty]
  have len : (internalPoints p).card + E.card = (polar p).card :=
    card_filter_add_card_filter_not (fun x => polar x ∩ conic K = ∅)
  rw [polar_card] at len
  omega

omit ortho

private def pairAt (p x : Vertex K) := insert x (polar x ∩ polar p)

/-- The pairs induced by the polarity on a subset of a line. -/
def conjugatePairs (p : Vertex K) (S : Finset (Vertex K)) := S.image (pairAt p)

private theorem pair_partition {S : Finset (Vertex K)}
    (pairs : ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ polar x ∩ polar p = {y} ∧ polar y ∩ polar p = {x}) :
    (conjugatePairs p S).biUnion id = S ∧
    (↑(conjugatePairs p S) : Set (Finset (Vertex K))).PairwiseDisjoint id ∧
    (conjugatePairs p S).card * 2 = S.card ∧
    ∀ A ∈ conjugatePairs p S, A.card = 2 ∧ ∀ x ∈ A, polar x ∩ polar p ⊆ A := by
  have spec (A) (hA : A ∈ conjugatePairs p S) :
      A.card = 2 ∧ ∀ x ∈ A, x ∈ S ∧ pairAt p x = A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    obtain ⟨y,hy,ne,ex,ey⟩ := pairs x hx
    unfold pairAt
    rw [ex,card_pair ne.symm]
    refine ⟨rfl, ?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hx,by rw [ex]⟩
    · rw [mem_singleton] at hz
      subst z
      exact ⟨hy,by rw [ey,pair_comm]⟩
  have cover : (conjugatePairs p S).biUnion id = S := by
    ext x
    rw [mem_biUnion]
    exact ⟨fun ⟨A,hA,hx⟩ => ((spec A hA).2 x hx).1,
      fun hx => ⟨pairAt p x, mem_image_of_mem _ hx, mem_insert_self ..⟩⟩
  have disj : (↑(conjugatePairs p S) : Set (Finset (Vertex K))).PairwiseDisjoint id := by
    apply pairwiseDisjoint_iff.mpr
    rintro A hA B hB ⟨x,hx⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact ((spec A hA).2 x ha).2.symm.trans ((spec B hB).2 x hb).2
  refine ⟨cover,disj,?_,fun A hA => ⟨(spec A hA).1,fun x hx => ?_⟩⟩
  · have len := congrArg Finset.card cover
    rw [card_biUnion disj] at len
    exact (sum_const_nat (fun A hA => (spec A hA).1)).symm.trans len
  · rw [← ((spec A hA).2 x hx).2]
    exact subset_insert ..

include ortho in
/-- Both the whole line and its internal part split into conjugate pairs. -/
theorem external_partition (h3 : Fintype.card K % 4 = 3) (hp : Represents f p (0,0,1))
    {S : Finset (Vertex K)} (hs : S = polar p ∨ S = internalPoints p) :
    (conjugatePairs p S).biUnion id = S ∧
    (↑(conjugatePairs p S) : Set (Finset (Vertex K))).PairwiseDisjoint id ∧
    (conjugatePairs p S).card * 2 = S.card ∧
    ∀ A ∈ conjugatePairs p S, A.card = 2 ∧ ∀ x ∈ A, polar x ∩ polar p ⊆ A := by
  apply pair_partition
  intro x hx
  have hl : x ∈ polar p := by
    rcases hs with rfl | rfl
    · exact hx
    · exact (mem_filter.mp hx).1
  obtain ⟨_,_,h⟩ := on_line ortho hp hl
  obtain ⟨y,_,ne,ex,ey,iv⟩ := external_conjugate ortho h3 hp h
  have hy : y ∈ polar p := (mem_inter.mp (show y ∈ polar x ∩ polar p by rw [ex]; simp)).2
  refine ⟨y,?_,ne,ex,ey⟩
  rcases hs with rfl | rfl
  · exact hy
  · exact mem_filter.mpr ⟨hy,iv.mp (mem_filter.mp hx).2⟩

include ortho in
theorem external_pair_counts (h3 : Fintype.card K % 4 = 3) (hp : Represents f p (0,0,1)) :
    (conjugatePairs p (polar p)).card = (Fintype.card K + 1) / 2 ∧
    (conjugatePairs p (internalPoints p)).card = (Fintype.card K + 1) / 4 := by
  have line := (external_partition ortho h3 hp (.inl rfl)).2.2.1
  have inner := (external_partition ortho h3 hp (.inr rfl)).2.2.1
  rw [polar_card] at line
  rw [external_internal_count ortho h3 hp] at inner
  omega

variable {q r : ℕ} {S : Finset (Vertex K)}

/-- Choosing r internal pairs gives a set of size 2r closed under conjugation. -/
theorem external_selection (h3 : Fintype.card K % 4 = 3) (hr : 4*r ≤ Fintype.card K + 1) :
    ∃ (p : Vertex K) (S : Finset (Vertex K)), p ∉ polar p ∧ polar p ∩ conic K = ∅ ∧
      S ⊆ internalPoints p ∧ S.card = 2*r ∧ ∀ x ∈ S, polar x ∩ polar p ⊆ S := by
  obtain ⟨g,p,hg,hp⟩ := external_coordinates h3
  obtain ⟨off,_,empty,_⟩ := external_line hg h3 hp
  obtain ⟨cover,disj,_,spec⟩ := external_partition hg h3 hp (.inr rfl)
  obtain ⟨P,sub,len⟩ := exists_subset_card_eq
    (show r ≤ (conjugatePairs p (internalPoints p)).card by
      rw [(external_pair_counts hg h3 hp).2]; omega)
  refine ⟨p,P.biUnion id,off,empty,?_,?_,?_⟩
  · rw [← cover]
    exact biUnion_subset_biUnion_of_subset_left id sub
  · rw [card_biUnion (disj.subset sub)]
    simp only [id_eq]
    rw [sum_const_nat (fun A hA => (spec A (sub hA)).1),len,Nat.mul_comm]
  · intro x hx y hy
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨A,hA,(spec A (sub hA)).2 x hx hy⟩

/-- Absolute vertices lose no neighbors. On the external line only the
pole is lost, and off the line at most one deleted point is incident. -/
theorem external_degree (empty : polar p ∩ conic K = ∅) (sub : S ⊆ internalPoints p)
    (closed : ∀ y ∈ S, polar y ∩ polar p ⊆ S) {x : Vertex K} (hx : x ∉ insert p S) :
    Fintype.card K ≤ (full x \ insert p S).card := by
  have ne : x ≠ p := fun e => hx (mem_insert.mpr (.inl e))
  have keep : x ∉ S := fun h => hx (mem_insert_of_mem h)
  have hc := card_inter_add_card_sdiff (full x) (insert p S)
  rw [red_card] at hc
  split at hc
  · rename_i abs
    have noneLost : full x ∩ insert p S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨red,del⟩ := mem_inter.mp hy
      have miss : polar y ∩ conic K = ∅ := by
        rcases mem_insert.mp del with rfl | hs
        · exact empty
        · exact (mem_filter.mp (sub hs)).2
      exact eq_empty_iff_forall_notMem.mp miss x
        (mem_inter.mpr ⟨reciprocity.mp (mem_red.mp red).2,mem_conic.mpr abs⟩)
    rw [noneLost,card_empty] at hc
    omega
  · suffices (full x ∩ insert p S).card ≤ 1 by omega
    by_cases hl : x ∈ polar p
    · refine (card_le_card (t := {p}) ?_).trans (by simp)
      intro y hy
      obtain ⟨red,del⟩ := mem_inter.mp hy
      rcases mem_insert.mp del with eq | hs
      · exact mem_singleton.mpr eq
      exact (keep (closed y hs (mem_inter.mpr ⟨reciprocity.mp (mem_red.mp red).2,hl⟩))).elim
    · refine (card_le_card ?_).trans (meet ne).le
      intro y hy
      obtain ⟨red,del⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨(mem_red.mp red).2,?_⟩
      rcases mem_insert.mp del with rfl | hs
      · exact (hl (reciprocity.mp (mem_red.mp red).2)).elim
      exact (mem_filter.mp (sub hs)).1

/-- Deleting the pole and r internal pairs gives the lower bound,
including the single-pole deletion when r = 0. -/
theorem external_deletion (size : Fintype.card K = q) (h3 : q % 4 = 3) (hr : 4*r ≤ q+1) :
    Nonempty (C4BookGraph (q^2 + q - 2*r) (q^2 - q - 2*r)) := by
  obtain ⟨p,S,off,empty,sub,len,closed⟩ := external_selection (K := K) (r := r)
    (by rwa [size]) (by rwa [size])
  have out : p ∉ S := fun h => off (mem_filter.mp (sub h)).1
  refine C4BookGraph.of_finset (insert p S)ᶜ full ?_ full_loopless full_symmetric full_c4 ?_
  · rw [card_compl, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, size, ← sq,
      card_insert_of_notMem out,len]
    omega
  intro x hx y hy ne _
  rw [← sdiff_eq_inter_compl, union_sdiff_distrib]
  have dx := external_degree empty sub closed (mem_compl.mp hx)
  have dy := external_degree empty sub closed (mem_compl.mp hy)
  have cap := (card_le_card (inter_subset_inter (sdiff_subset (t := insert p S))
    (sdiff_subset (t := insert p S)))).trans (full_c4 ne)
  have := card_union_add_card_inter (full x \ insert p S) (full y \ insert p S)
  omega

end PolarityDeletion

/-! ## Exact values and intervening offsets -/

private theorem field_for_order {q : ℕ} (pp : IsPrimePow q) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = q := by
  obtain ⟨p,m,hp,hm,rfl⟩ := (isPrimePow_nat_iff q).mp pp
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p m)
  refine ⟨GaloisField p m,inferInstance,inferInstance,?_⟩
  rw [← Nat.card_eq_fintype_card,GaloisField.card p m (by omega)]

private theorem offset_upper {q k : ℕ} (hq : 4 ≤ q) (hi : k ≤ q+1) :
    C4BookGraph (q^2 + q + 1 - k) (q^2 - q - k) → False := by
  match k with
  | 0 => exact r_c4_book_sub0_le q hq
  | 1 => exact r_c4_book_sub1_le q hq
  | k+2 =>
    have h := Nat.sub_add_cancel (show 1 ≤ q by omega)
    have sq : (q-1)^2 + 2*q = q^2 + 1 := by
      nlinarith only [h,congrArg (fun x : ℕ => x^2) h]
    convert r_c4_book_lilp_thm1 q (q+1-(k+2)) hq (by omega) using 2 <;> omega

/-- External-line deletion for prime powers congruent to three modulo four. -/
theorem r_c4_book_mod4_eq3_external_exact (q r : ℕ) (pp : IsPrimePow q)
    (h3 : q % 4 = 3) (hq : 7 ≤ q) (hr : 4*r ≤ q+1) :
    IsExactC4Book (q^2 - q - 2*r) (q^2 + q + 1 - 2*r) := by
  classical
  obtain ⟨K,_,_,size⟩ := field_for_order pp
  refine ⟨?_,offset_upper (by omega) (by omega)⟩
  rw [show q^2 + q + 1 - 2*r - 1 = q^2 + q - 2*r by omega]
  exact external_deletion size h3 hr

/-- In characteristic two the segment may have any length from zero to q − 1. -/
theorem r_c4_book_even_prime_power_all_offsets_exact (q k : ℕ) (pp : IsPrimePow q)
    (even : Even q) (hq : 4 ≤ q) (hi : k ≤ q-1) :
    IsExactC4Book (q^2 - q - k) (q^2 + q + 1 - k) := by
  classical
  obtain ⟨K,_,_,size⟩ := field_for_order pp
  have : CharP K 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr
    (by rw [size]; exact Nat.even_iff.mp even))
  refine ⟨?_,offset_upper hq (by omega)⟩
  rw [show q^2 + q + 1 - k - 1 = q^2 + q - k by omega]
  exact even_segment size hi

/-- Every prime power q ≥ 4 gives exact thresholds at the even offsets
2r for 1 ≤ r ≤ ⌊(q + 3)/4⌋. -/
theorem r_c4_book_all_prime_power_even_offset_exact (q r : ℕ) (pp : IsPrimePow q)
    (hq : 4 ≤ q) (lo : 1 ≤ r) (hi : r ≤ (q+3)/4) :
    IsExactC4Book (q^2 - q - 2*r) (q^2 + q + 1 - 2*r) := by
  by_cases even : Even q
  · exact r_c4_book_even_prime_power_all_offsets_exact q (2*r) pp even hq (by omega)
  rw [Nat.even_iff] at even
  by_cases h3 : q % 4 = 3
  · exact r_c4_book_mod4_eq3_external_exact q r pp h3 (by omega) (by omega)
  have paired := r_c4_book_prime_power_paired_secant_exact q (r-1) pp (by omega) (by omega)
  rwa [show 2*(r-1)+2 = 2*r by omega,
    show q^2 + q - (2*(r-1)+1) = q^2 + q + 1 - 2*r by omega] at paired

/-- Increasing the page count by one preserves the lower bound. At the
preceding odd offset the upper bound increases by just one. -/
theorem r_c4_book_all_prime_power_odd_offset_width1 (q r : ℕ) (pp : IsPrimePow q)
    (hq : 4 ≤ q) (lo : 1 ≤ r) (hi : r ≤ (q+3)/4) :
    Nonempty (C4BookGraph (q^2 + q - 2*r) (q^2 - q - 2*r + 1)) ∧
      (C4BookGraph (q^2 + q + 2 - 2*r) (q^2 - q - 2*r + 1) → False) := by
  constructor
  · have lower := (r_c4_book_all_prime_power_even_offset_exact q r pp hq lo hi).1
    rw [show q^2 + q + 1 - 2*r - 1 = q^2 + q - 2*r by omega] at lower
    obtain ⟨G⟩ := lower
    exact ⟨{ G with pages := fun ne blue => Nat.lt_succ_of_lt (G.pages ne blue) }⟩
  · have : 2*q ≤ q^2 := by nlinarith
    convert offset_upper (k := 2*r-1) hq (by omega) using 2 <;> omega

/-! ## Exact values and two consecutive candidates for odd offsets -/

theorem r_c4_b16_eq_27 : IsExactC4Book 16 27 := by
  apply r_c4_book_all_prime_power_even_offset_exact 5 2 <;> decide +kernel

theorem r_c4_b38_eq_53 : IsExactC4Book 38 53 := by
  apply r_c4_book_all_prime_power_even_offset_exact 7 2 <;> decide +kernel

theorem r_c4_b39_window :
    Nonempty (C4BookGraph 52 39) ∧ (C4BookGraph 54 39 → False) := by
  apply r_c4_book_all_prime_power_odd_offset_width1 7 2 <;> decide +kernel

theorem r_c4_b52_eq_69 : IsExactC4Book 52 69 := by
  apply r_c4_book_all_prime_power_even_offset_exact 8 2 <;> decide +kernel

theorem r_c4_b69_window :
    Nonempty (C4BookGraph 86 69) ∧ (C4BookGraph 88 69 → False) := by
  apply r_c4_book_all_prime_power_odd_offset_width1 9 2 <;> decide +kernel

theorem r_c4_b67_window :
    Nonempty (C4BookGraph 84 67) ∧ (C4BookGraph 86 67 → False) := by
  apply r_c4_book_all_prime_power_odd_offset_width1 9 3 <;> decide +kernel

theorem r_c4_b106_eq_129 : IsExactC4Book 106 129 := by
  apply r_c4_book_all_prime_power_even_offset_exact 11 2 <;> decide +kernel

theorem r_c4_b107_window :
    Nonempty (C4BookGraph 128 107) ∧ (C4BookGraph 130 107 → False) := by
  apply r_c4_book_all_prime_power_odd_offset_width1 11 2 <;> decide +kernel

theorem r_c4_b104_eq_127 : IsExactC4Book 104 127 := by
  apply r_c4_book_all_prime_power_even_offset_exact 11 3 <;> decide +kernel

theorem r_c4_b105_window :
    Nonempty (C4BookGraph 126 105) ∧ (C4BookGraph 128 105 → False) := by
  apply r_c4_book_all_prime_power_odd_offset_width1 11 3 <;> decide +kernel

theorem r_c4_b152_eq_179 : IsExactC4Book 152 179 := by
  apply r_c4_book_all_prime_power_even_offset_exact 13 2 <;> decide +kernel

theorem r_c4_b150_eq_177 : IsExactC4Book 150 177 := by
  apply r_c4_book_all_prime_power_even_offset_exact 13 3 <;> decide +kernel

theorem r_c4_b148_eq_175 : IsExactC4Book 148 175 := by
  apply r_c4_book_all_prime_power_even_offset_exact 13 4 <;> decide +kernel

theorem r_c4_b270_eq_305 : IsExactC4Book 270 305 := by
  apply r_c4_book_all_prime_power_even_offset_exact 17 1 <;> decide +kernel

theorem r_c4_b268_eq_303 : IsExactC4Book 268 303 := by
  apply r_c4_book_all_prime_power_even_offset_exact 17 2 <;> decide +kernel

theorem r_c4_b266_eq_301 : IsExactC4Book 266 301 := by
  apply r_c4_book_all_prime_power_even_offset_exact 17 3 <;> decide +kernel

theorem r_c4_b264_eq_299 : IsExactC4Book 264 299 := by
  apply r_c4_book_all_prime_power_even_offset_exact 17 4 <;> decide +kernel

theorem r_c4_b262_eq_297 : IsExactC4Book 262 297 := by
  apply r_c4_book_all_prime_power_even_offset_exact 17 5 <;> decide +kernel

theorem r_c4_b340_eq_379 : IsExactC4Book 340 379 := by
  apply r_c4_book_all_prime_power_even_offset_exact 19 1 <;> decide +kernel

theorem r_c4_b338_eq_377 : IsExactC4Book 338 377 := by
  apply r_c4_book_all_prime_power_even_offset_exact 19 2 <;> decide +kernel

theorem r_c4_b336_eq_375 : IsExactC4Book 336 375 := by
  apply r_c4_book_all_prime_power_even_offset_exact 19 3 <;> decide +kernel

theorem r_c4_b334_eq_373 : IsExactC4Book 334 373 := by
  apply r_c4_book_all_prime_power_even_offset_exact 19 4 <;> decide +kernel

theorem r_c4_b332_eq_371 : IsExactC4Book 332 371 := by
  apply r_c4_book_all_prime_power_even_offset_exact 19 5 <;> decide +kernel
