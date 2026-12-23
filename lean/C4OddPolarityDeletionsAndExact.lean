import C4OddFRS7Infinite
import C4BookLiLPAndWitnesses

/-!
# Deletions in the orthogonal polarity graph

Use the charts [1:a:b], [0:1:s] and [0:0:1] for the form xz' + zx' + yy'.
A polar includes its absolute point when tangent. Red neighborhoods omit loops.
The two conventions give different counts when a deleted line contains its pole.
-/

open Finset OrthogonalPolarity OddFRS

namespace PolarityDeletion

abbrev Vertex (K : Type*) := Option (Point K)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The polar in the complete projective plane. -/
def polar : Vertex K → Finset (Vertex K)
  | none => insert none (full none)
  | some (.inl p) => (line (.inl p)).image some
  | some (.inr s) => insert none ((line (.inr s)).image some)

@[simp] theorem some_polar {x y : Point K} :
    some y ∈ polar (some x) ↔ y ∈ line x := by
  cases x <;> simp [polar]

theorem reciprocity {x y : Vertex K} : y ∈ polar x ↔ x ∈ polar y := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · cases y <;> simp [polar, full]
  · cases x <;> simp [polar, full]
  · rw [some_polar, some_polar, symmetric]

theorem mem_red {x y : Vertex K} : y ∈ full x ↔ y ≠ x ∧ y ∈ polar x := by
  rcases x with _ | x <;> rcases y with _ | y
  · simp [full]
  · cases y <;> simp [polar, full]
  · cases x <;> simp [polar, full]
  · simp [some_mem, red]

theorem polar_card (x : Vertex K) : (polar x).card = Fintype.card K + 1 := by
  rcases x with _ | (⟨a,b⟩ | s)
  · rw [polar, card_insert_of_notMem (full_loopless _), full, card_image_of_injective,
      card_univ]
    exact fun _ _ h => Sum.inr.inj (Option.some.inj h)
  · rw [polar, card_image_of_injective _ (Option.some_injective _), affine_card]
  · rw [polar, card_insert_of_notMem (by simp), card_image_of_injective _
      (Option.some_injective _), infty_card]

theorem red_card (x : Vertex K) :
    (full x).card = if x ∈ polar x then Fintype.card K else Fintype.card K + 1 := by
  have he : full x = (polar x).erase x := by ext; rw [mem_red, mem_erase]
  rw [he, card_erase_eq_ite, polar_card, Nat.add_sub_cancel]

private theorem meet_infinity (x : Point K) :
    (polar none ∩ polar (some x)).card = 1 := by
  apply card_eq_one.mpr
  rcases x with ⟨a,b⟩ | s
  · refine ⟨some (.inr (-a)), ?_⟩
    ext (_ | (p | t)) <;> simp [polar, full]
  · refine ⟨none, ?_⟩
    ext (_ | (p | t)) <;> simp [polar, full]

/-- Any two distinct polars meet in exactly one point, including parallel affine lines. -/
theorem meet {x y : Vertex K} (h : x ≠ y) : (polar x ∩ polar y).card = 1 := by
  rcases x with _ | x <;> rcases y with _ | y
  · exact (h rfl).elim
  · exact meet_infinity _
  · rw [inter_comm]; exact meet_infinity _
  have ne : x ≠ y := fun e => h (congrArg some e)
  have affine (hn : none ∉ polar (some x) ∩ polar (some y))
      (z : Point K) (hx : z ∈ line x) (hy : z ∈ line y) :
      (polar (some x) ∩ polar (some y)).card = 1 := by
    refine card_eq_one.mpr ⟨some z, ?_⟩
    ext w
    rw [mem_singleton]
    constructor
    · rintro hw
      rcases w with _ | w
      · exact (hn hw).elim
      rw [mem_inter, some_polar, some_polar] at hw
      exact congrArg some (card_le_one_iff.mp (line_inter ne)
        (mem_inter.mpr hw) (mem_inter.mpr ⟨hx, hy⟩))
    · rintro rfl
      exact mem_inter.mpr ⟨some_polar.mpr hx, some_polar.mpr hy⟩
  rcases x with ⟨a,b⟩ | s <;> rcases y with ⟨c,d⟩ | t
  · by_cases hac : a = c
    · subst c
      exact affine (by simp [polar]) (.inr (-a)) (by simp) (by simp)
    let u := (d - b) / (a - c)
    have hu : u * (a - c) = d - b := div_mul_cancel₀ _ (sub_ne_zero.mpr hac)
    apply affine (by simp [polar]) (.inl (u, -(b + a*u))) (by simp)
    rw [affine_affine]
    linear_combination -hu
  · exact affine (by simp [polar]) (.inl (-t, -(b + a*(-t)))) (by simp) (by simp)
  · exact affine (by simp [polar]) (.inl (-s, -(d + c*(-s)))) (by simp) (by simp)
  · refine card_eq_one.mpr ⟨none, ?_⟩
    ext (_ | z)
    · simp [polar]
    · rw [mem_inter, some_polar, some_polar, ← mem_inter,
        parallel (fun e => ne (congrArg Sum.inr e))]
      simp

theorem independent {x y : Vertex K} (hx : x ∈ polar x) (hy : y ∈ polar y)
    (h : y ∈ polar x) : x = y := by
  by_contra ne
  exact ne (card_le_one_iff.mp (meet ne).le (mem_inter.mpr ⟨hx, reciprocity.mp h⟩)
    (mem_inter.mpr ⟨h, hy⟩))

/-- The intersection of the polars of a blue pair survives removal of both loops. -/
theorem common_red {x y : Vertex K} (ne : x ≠ y) (blue : y ∉ full x) :
    (full x ∩ full y).card = 1 := by
  have hn : y ∉ polar x := fun h => blue (mem_red.mpr ⟨ne.symm, h⟩)
  have he : full x ∩ full y = polar x ∩ polar y := by
    ext z
    simp only [mem_inter, mem_red]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h =>
      ⟨⟨by rintro rfl; exact hn (reciprocity.mp h.2), h.1⟩,
       ⟨by rintro rfl; exact hn h.1, h.2⟩⟩⟩
  rw [he, meet ne]

/-- The base count is q² − q − 2, with one extra page per absolute endpoint. -/
theorem blue_pages {x y : Vertex K} (ne : x ≠ y) (blue : y ∉ full x) :
    (univ \ insert x (insert y (full x ∪ full y))).card =
      Fintype.card K ^ 2 - Fintype.card K - 2 +
        (if x ∈ polar x then 1 else 0) + (if y ∈ polar y then 1 else 0) := by
  have hx : x ∉ full y := mt full_symmetric.mp blue
  have hc := card_union_add_card_inter (full x) (full y)
  rw [common_red ne blue, red_card, red_card] at hc
  have hq := Fintype.one_lt_card (α := K)
  have : Fintype.card K + 2 ≤ Fintype.card K ^ 2 := by nlinarith
  rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem
    (by simp [ne, full_loopless, hx]), card_insert_of_notMem (by simp [full_loopless, blue]),
    card_univ, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, ← sq]
  split_ifs at * <;> omega

/-- The absolute points of the polarity. -/
def conic (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (Vertex K) :=
  univ.filter fun x => x ∈ polar x

@[simp] theorem mem_conic {x : Vertex K} : x ∈ conic K ↔ x ∈ polar x := by simp [conic]

private def point (t : K) : Vertex K := some (.inl (t, -(t^2) / 2))

private theorem param (h2 : (2 : K) ≠ 0) :
    conic K = insert none (univ.image point) := by
  ext (_ | (⟨a,b⟩ | s))
  · simp [polar]
  · simp [point, div_eq_iff h2]
    constructor <;> intro h <;> linear_combination -h
  · simp [point]

theorem conic_card (h2 : (2 : K) ≠ 0) : (conic K).card = Fintype.card K + 1 := by
  rw [param h2, card_insert_of_notMem (by simp [point]), card_image_of_injective, card_univ]
  exact fun _ _ h => congrArg Prod.fst (Sum.inl.inj (Option.some.inj h))

theorem off_conic_card (h2 : (2 : K) ≠ 0) : (conic K)ᶜ.card = Fintype.card K ^ 2 := by
  rw [card_compl, conic_card h2, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, sq]
  omega

/-- On an affine polar the two possible parameters are reflections about its slope parameter. -/
theorem conic_cut (h2 : (2 : K) ≠ 0) (p : Vertex K) :
    (polar p ∩ conic K).card ≤ 2 := by
  rw [param h2]
  rcases p with _ | (⟨a,b⟩ | s)
  · refine (card_le_card (t := {none}) ?_).trans (by simp)
    intro x hx
    rcases mem_inter.mp hx with ⟨hp, hc⟩
    rcases mem_insert.mp hc with rfl | ht
    · simp
    obtain ⟨t, _, rfl⟩ := mem_image.mp ht
    simp [point, polar, full] at hp
  · let L := polar (some (.inl (a,b))) ∩ insert none (univ.image point)
    have root (x) (hx : x ∈ L) : ∃ t, x = point t ∧ (t-a)^2 = a^2 + 2*b := by
      obtain ⟨hp, hc⟩ := mem_inter.mp hx
      rcases mem_insert.mp hc with rfl | ht
      · simp [polar] at hp
      obtain ⟨t, _, rfl⟩ := mem_image.mp ht
      refine ⟨t, rfl, ?_⟩
      simp only [point, some_polar, affine_affine] at hp
      have hh := div_mul_cancel₀ (-(t^2)) h2
      linear_combination -2 * hp + hh
    change L.card ≤ 2
    rcases L.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    obtain ⟨t, _, ht⟩ := root x hx
    refine (card_le_card (t := {point t, point (2*a-t)}) ?_).trans card_le_two
    intro y hy
    obtain ⟨u, rfl, hu⟩ := root y hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans ht.symm) with e | e
    · rw [show u = t by linear_combination e]
      exact mem_insert_self _ _
    · rw [show u = 2*a-t by linear_combination e]
      exact mem_insert_of_mem (mem_singleton_self _)
  · refine (card_le_card (t := {none, point (-s)}) ?_).trans card_le_two
    intro x hx
    obtain ⟨hp, hc⟩ := mem_inter.mp hx
    rcases mem_insert.mp hc with rfl | ht
    · exact mem_insert_self _ _
    obtain ⟨t, _, rfl⟩ := mem_image.mp ht
    simp only [point, some_polar, infty_affine] at hp
    rw [hp]
    exact mem_insert_of_mem (mem_singleton_self _)

/-- The pole of the secant through any two distinct absolute points is nonabsolute. -/
theorem secant (h2 : (2 : K) ≠ 0) {a b : Vertex K}
    (ha : a ∈ conic K) (hb : b ∈ conic K) (ne : a ≠ b) :
    ∃ p, polar a ∩ polar b = {p} ∧ p ∉ polar p ∧ polar p ∩ conic K = {a,b} := by
  obtain ⟨p,hp⟩ := card_eq_one.mp (meet ne)
  have ⟨ap,bp⟩ := mem_inter.mp (hp.symm ▸ mem_singleton_self p :
    p ∈ polar a ∩ polar b)
  refine ⟨p, hp, fun h => ne ((independent (mem_conic.mp ha) h ap).trans
    (independent (mem_conic.mp hb) h bp).symm), ?_⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [card_pair ne]; exact conic_cut h2 _)
  exact insert_subset_iff.mpr ⟨mem_inter.mpr ⟨reciprocity.mp ap, ha⟩,
    singleton_subset_iff.mpr (mem_inter.mpr ⟨reciprocity.mp bp, hb⟩)⟩

variable {q k r : ℕ} {D S : Finset (Vertex K)} {p x : Vertex K}

/-- A one-edge deficit is harmless with one unit of slack if all deficient vertices
shared a single deleted neighbor. They cannot share a second neighbor. -/
private theorem shared_loss (size : Fintype.card K = q) {N n d : ℕ} (z : Vertex K)
    (order : q^2 + q + 1 - D.card = N) (gap : N ≤ n + 2*d)
    (deg : ∀ x ∉ D, d ≤ (full x \ D).card ∨
      (d ≤ (full x \ D).card + 1 ∧ z ∈ full x ∩ D ∧ N < n + 2*d)) :
    Nonempty (C4BookGraph N n) := by
  refine C4BookGraph.of_finset Dᶜ full ?_ full_loopless full_symmetric full_c4 ?_
  · rw [card_compl, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, size, ← sq, order]
  intro x hx y hy ne _
  rw [← sdiff_eq_inter_compl, union_sdiff_distrib]
  rw [mem_compl] at hx hy
  have hc := card_union_add_card_inter (full x \ D) (full y \ D)
  have cap := (card_le_card (inter_subset_inter (sdiff_subset (t := D))
    (sdiff_subset (t := D)))).trans (full_c4 ne)
  rcases deg x hx with dx | ⟨dx,hx',gx⟩ <;> rcases deg y hy with dy | ⟨dy,hy',gy⟩ <;> try omega
  have empty : (full x \ D) ∩ (full y \ D) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    simp only [mem_inter, mem_sdiff] at hw hx' hy'
    exact hw.1.2 ((card_le_one_iff.mp (full_c4 ne) (mem_inter.mpr ⟨hx'.1,hy'.1⟩)
      (mem_inter.mpr ⟨hw.1.1,hw.2.1⟩)) ▸ hx'.2)
  rw [empty,card_empty] at hc
  omega

private theorem min_degree (size : Fintype.card K = q) {N n d : ℕ}
    (order : q^2 + q + 1 - D.card = N) (gap : N ≤ n + 2*d)
    (deg : ∀ x ∉ D, d ≤ (full x \ D).card) : Nonempty (C4BookGraph N n) :=
  shared_loss size none order gap fun x hx => .inl (deg x hx)

private theorem loss (ne : x ≠ p) (sub : S ⊆ polar p) : (full x ∩ S).card ≤ 1 :=
  (card_le_card (inter_subset_inter (fun _ hz => (mem_red.mp hz).2) sub)).trans (meet ne).le

omit [Field K] [Fintype K] in
private theorem two_losses {T : Finset (Vertex K)} (h : (D ∩ S).card ≤ 1)
    (g : (D ∩ T).card ≤ 1) : (D ∩ (S ∪ T)).card ≤ 2 := by
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add h g)

/-- In a deleted line segment, at most two points fail to be common blue neighbors
of a surviving pair whose endpoints differ from the pole. -/
theorem segment_drop {y : Vertex K} (sub : S ⊆ polar p) (hx : x ≠ p) (hy : y ≠ p) :
    S.card - 2 ≤ (S \ (full x ∪ full y)).card := by
  have := two_losses (D := S) (S := full x) (T := full y)
    (by rw [inter_comm]; exact loss hx sub) (by rw [inter_comm]; exact loss hy sub)
  have := card_inter_add_card_sdiff S (full x ∪ full y)
  omega

/-- The two disjoint tangent contributions are at least q − 1 and r − 2. -/
theorem two_tangent_drop {b y : Vertex K} (hp : p ∈ polar p) (hb : b ∈ S)
    (sub : S ⊆ polar b) (disj : Disjoint (polar p) S)
    (hx : x ∉ polar p ∪ S) (hy : y ∉ polar p ∪ S) :
    Fintype.card K + S.card - 3 ≤ ((polar p ∪ S) \ (full x ∪ full y)).card := by
  have first := segment_drop (show polar p ⊆ polar p from Subset.rfl)
    (show x ≠ p by rintro rfl; exact hx (mem_union_left _ hp))
    (show y ≠ p by rintro rfl; exact hy (mem_union_left _ hp))
  have second := segment_drop sub
    (show x ≠ b by rintro rfl; exact hx (mem_union_right _ hb))
    (show y ≠ b by rintro rfl; exact hy (mem_union_right _ hb))
  rw [polar_card] at first
  rw [union_sdiff_distrib, card_union_of_disjoint (disj.mono sdiff_subset sdiff_subset)]
  omega

/-- A tangent segment containing its point of contact costs at most one edge per survivor. -/
theorem tangent (size : Fintype.card K = q) (hp : p ∈ S) (sub : S ⊆ polar p)
    (len : S.card = k) :
    Nonempty (C4BookGraph (q^2 + q + 1 - k) (q^2 - q + 3 - k)) := by
  apply min_degree (D := S) (d := q-1) size (by rw [len]) (by omega)
  intro x hx
  have := loss (show x ≠ p by rintro rfl; contradiction) sub
  have := full_degree_min x
  have := card_inter_add_card_sdiff (full x) S
  omega

/-- Two disjoint segments. The first is a full tangent and the second contains its pole. -/
theorem two_tangents (size : Fintype.card K = q) (hp : p ∈ polar p) {b : Vertex K}
    (hb : b ∈ S) (sub : S ⊆ polar b) (disj : Disjoint (polar p) S) (len : S.card = r) :
    Nonempty (C4BookGraph (q^2 - r) (q^2 - 2*q + 4 - r)) := by
  apply min_degree (D := polar p ∪ S) (d := q-2) size
  · rw [card_union_of_disjoint disj, polar_card, size, len]
    omega
  · omega
  intro x hx
  have hp' : x ≠ p := by rintro rfl; exact hx (mem_union_left _ hp)
  have hb' : x ≠ b := by rintro rfl; exact hx (mem_union_right _ hb)
  have := two_losses (loss hp' (Subset.rfl)) (loss hb' sub)
  have := full_degree_min x
  have := card_inter_add_card_sdiff (full x) (polar p ∪ S)
  omega

private theorem secant_loss (hp : p ∉ polar p) (cover : polar p ∩ conic K ⊆ S)
    (sub : S ⊆ polar p) (hx : x ∉ insert p S) :
    (full x ∩ insert p S).card ≤ 1 + (if S ⊆ conic K then 0 else 1) ∧
    (x ∈ polar x → (full x ∩ insert p S).card ≤ (if S ⊆ conic K then 0 else 1)) := by
  have ne : x ≠ p := by rintro rfl; exact hx (mem_insert_self _ _)
  have out : x ∉ S := fun h => hx (mem_insert_of_mem h)
  have cap := loss ne sub
  by_cases onLine : x ∈ polar p
  · have off : x ∉ polar x := fun h =>
      out (cover (mem_inter.mpr ⟨onLine, mem_conic.mpr h⟩))
    refine ⟨?_, fun h => (off h).elim⟩
    rw [inter_insert_of_mem (mem_red.mpr ⟨ne.symm, reciprocity.mp onLine⟩)]
    split
    · rename_i abs
      have empty : full x ∩ S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hr,hs⟩ := mem_inter.mp hz
        have hzp : z ≠ p := by rintro rfl; exact hp (sub hs)
        exact (mem_red.mp hr).1 (card_le_one_iff.mp (meet hzp).le
          (mem_inter.mpr ⟨mem_conic.mp (abs hs), sub hs⟩)
          (mem_inter.mpr ⟨reciprocity.mp (mem_red.mp hr).2, onLine⟩))
      simp [empty]
    · exact (card_insert_le _ _).trans (by omega)
  have hn : p ∉ full x := fun h => onLine (reciprocity.mp (mem_red.mp h).2)
  rw [inter_insert_of_notMem hn]
  refine ⟨by omega, fun ha => ?_⟩
  split
  · rename_i abs
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hr,hs⟩ := mem_inter.mp hz
    exact (mem_red.mp hr).1 (independent ha (mem_conic.mp (abs hs)) (mem_red.mp hr).2).symm
  · exact cap

/-- Removing the pole and both absolute points of a secant preserves minimum degree q. -/
theorem delete_triple (size : Fintype.card K = q) (hp : p ∉ polar p)
    (cut : polar p ∩ conic K = S) (len : S.card = 2) :
    Nonempty (C4BookGraph (q^2 + q - 2) (q^2 - q - 2)) := by
  have sub : S ⊆ polar p := cut ▸ inter_subset_left
  have abs : S ⊆ conic K := cut ▸ inter_subset_right
  apply min_degree (D := insert p S) (d := q) size
  · rw [card_insert_of_notMem (mt (@sub p) hp), len]
    omega
  · omega
  intro x hx
  have h := secant_loss hp cut.subset sub hx
  rw [if_pos abs] at h
  have hc := card_inter_add_card_sdiff (full x) (insert p S)
  rw [red_card] at hc
  split at hc <;> grind

/-- Extending the deleted secant segment costs at most one further edge per survivor. -/
theorem delete_secant (size : Fintype.card K = q) (hp : p ∉ polar p)
    (cover : polar p ∩ conic K ⊆ S) (sub : S ⊆ polar p) (len : S.card = k) :
    Nonempty (C4BookGraph (q^2 + q - k) (q^2 - q - k + 2)) := by
  apply min_degree (D := insert p S) (d := q-1) size
  · rw [card_insert_of_notMem (mt (@sub p) hp), len]
    omega
  · omega
  intro x hx
  have h := secant_loss hp cover sub hx
  have hc := card_inter_add_card_sdiff (full x) (insert p S)
  rw [red_card] at hc
  split at hc <;> split at h <;> grind

private theorem field_of_order (pp : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff q).mp pp
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p m)
  refine ⟨GaloisField p m, inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p m (by omega)]

omit [DecidableEq K] in
private theorem odd_char (size : Fintype.card K = q) (odd : Odd q) : ringChar K ≠ 2 :=
  fun h => (Nat.not_even_iff_odd.mpr odd) (Nat.even_iff.mpr
    (size ▸ FiniteField.even_card_of_char_two h))

omit [DecidableEq K] in
private theorem odd_field (size : Fintype.card K = q) (odd : Odd q) : (2 : K) ≠ 0 :=
  Ring.two_ne_zero (odd_char size odd)

private theorem choose_secant (h2 : (2 : K) ≠ 0) :
    ∃ p : Vertex K, p ∉ polar p ∧ (polar p ∩ conic K).card = 2 := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp
    (show 1 < (conic K).card by rw [conic_card h2]; have := Fintype.card_pos (α := K); omega)
  obtain ⟨p,_,hp,cut⟩ := secant h2 ha hb ne
  exact ⟨p,hp,by rw [cut, card_pair ne]⟩

/-- In characteristic two, omit the nucleus from the part deleted at infinity.
Every remaining absolute point keeps its entire neighborhood. -/
theorem even_segment [CharP K 2] (size : Fintype.card K = q) (hk : k ≤ q - 1) :
    Nonempty (C4BookGraph (q^2 + q - k) (q^2 - q - k)) := by
  let T := (univ.erase 0 : Finset K).image (fun t => some (.inr t : Point K))
  have card : T.card = q - 1 := by
    unfold T
    rw [card_image_of_injective, card_erase_of_mem (mem_univ _),
      card_univ, size]
    exact fun _ _ h => Sum.inr.inj (Option.some.inj h)
  obtain ⟨S,sub,len⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
  have incl : insert none S ⊆ polar none := by
    apply insert_subset_iff.mpr
    refine ⟨by simp [polar], sub.trans ?_⟩
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    simp [polar, full]
  apply min_degree (D := insert none S) (d := q) size
  · have hn : none ∉ S := fun h => (show none ∉ T by simp [T]) (sub h)
    rw [card_insert_of_notMem hn, len]
    omega
  · omega
  intro x hx
  have cap := loss (show x ≠ none by rintro rfl; simp at hx) incl
  have hc := card_inter_add_card_sdiff (full x) (insert none S)
  rw [red_card] at hc
  split at hc
  · rename_i abs
    have empty : full x ∩ insert none S = ∅ := by
      rcases x with _ | (⟨a,b⟩ | s)
      · simp at hx
      · simp [CharTwo.add_self_eq_zero] at abs
        subst a
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hr,hd⟩ := mem_inter.mp hz
        rcases mem_insert.mp hd with rfl | hs
        · simp [full] at hr
        obtain ⟨t,ht,rfl⟩ := mem_image.mp (sub hs)
        exact (mem_erase.mp ht).1 (by simpa [some_mem, red] using hr)
      · simp at abs
    rw [empty,card_empty] at hc
    omega
  · omega

end PolarityDeletion

open PolarityDeletion

private theorem affine_book_size {q : ℕ} (hq : 1 < q) :
    (q-1)^2 + 2*q = q^2 + 1 := by
  have h := Nat.sub_add_cancel (show 1 ≤ q by omega)
  nlinarith only [h, congrArg (fun x : ℕ => x^2) h]

/-- A secant and its pole give a three-point deletion for every odd prime power. -/
theorem r_c4_book_odd_prime_power_sub2_ge (q : ℕ) (pp : IsPrimePow q) (odd : Odd q) :
    Nonempty (C4BookGraph (q^2 + q - 2) (q^2 - q - 2)) := by
  classical
  obtain ⟨K, _, _, size⟩ := field_of_order pp
  obtain ⟨p,hp,len⟩ := choose_secant (odd_field size odd)
  exact delete_triple size hp rfl len

/-- Li–Lin–Peng (2023), Corollary 1. For every prime power q ≥ 4,
the Ramsey number of a quadrilateral versus the book with q² − q − 2 pages is q² + q − 1. -/
theorem r_c4_book_prime_power_sub2_exact (q : ℕ) (pp : IsPrimePow q) (hq : 4 ≤ q) :
    Nonempty (C4BookGraph (q^2 + q - 2) (q^2 - q - 2)) ∧
    (C4BookGraph (q^2 + q - 1) (q^2 - q - 2) → False) := by
  constructor
  · by_cases odd : Odd q
    · exact r_c4_book_odd_prime_power_sub2_ge q pp odd
    classical
    obtain ⟨K, _, _, size⟩ := field_of_order pp
    have : CharP K 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr
      (by rw [size]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp odd)))
    exact even_segment size (by omega)
  · have := affine_book_size pp.one_lt
    convert r_c4_book_lilp_thm1 q (q-1) hq le_rfl using 2 <;> omega

/-- Delete the pole and k points of its secant, including both absolute points. -/
theorem r_c4_book_odd_prime_power_secant_pole_k_ge (q k : ℕ) (pp : IsPrimePow q)
    (odd : Odd q) (lo : 2 ≤ k) (hi : k ≤ q+1) :
    Nonempty (C4BookGraph (q^2 + q - k) (q^2 - q - k + 2)) := by
  classical
  obtain ⟨K, _, _, size⟩ := field_of_order pp
  obtain ⟨p,hp,len⟩ := choose_secant (odd_field size odd)
  obtain ⟨S,cover,sub,card⟩ := exists_subsuperset_card_eq
    (show polar p ∩ conic K ⊆ polar p from inter_subset_left) (len ▸ lo)
    (by rw [polar_card, size]; exact hi)
  exact delete_secant size hp cover sub card

/-- Delete a segment of a tangent through its absolute point. -/
theorem r_c4_book_odd_prime_power_tangent_k_ge (q k : ℕ) (pp : IsPrimePow q)
    (_odd : Odd q) (lo : 1 ≤ k) (hi : k ≤ q+1) :
    Nonempty (C4BookGraph (q^2 + q + 1 - k) (q^2 - q + 3 - k)) := by
  classical
  obtain ⟨K, _, _, size⟩ := field_of_order pp
  obtain ⟨S,h,sub,len⟩ := exists_subsuperset_card_eq
    (show {none} ⊆ polar (none : Vertex K) by simp [polar])
    (by simpa using lo) (by rw [polar_card, size]; exact hi)
  exact tangent size (singleton_subset_iff.mp h) sub len

/-- Delete a tangent and r further points of another tangent, including the second contact. -/
theorem r_c4_book_odd_prime_power_two_tangents_ge (q r : ℕ) (pp : IsPrimePow q)
    (_odd : Odd q) (lo : 1 ≤ r) (hi : r ≤ q) :
    Nonempty (C4BookGraph (q^2 - r) (q^2 - 2*q + 4 - r)) := by
  classical
  obtain ⟨K, _, _, size⟩ := field_of_order pp
  let b := some (origin K)
  have ne : b ≠ none := by simp [b]
  have len : (polar b \ polar none).card = q := by
    have h := card_inter_add_card_sdiff (polar b) (polar none)
    rw [meet ne, polar_card, size] at h
    omega
  obtain ⟨S,h,sub,card⟩ := exists_subsuperset_card_eq
    (show {b} ⊆ polar b \ polar none by simp [b,origin,polar,full,line])
    (by simpa using lo) (by rw [len]; exact hi)
  exact two_tangents size (by simp [polar] : (none : Vertex K) ∈ polar none)
    (singleton_subset_iff.mp h) (sub.trans sdiff_subset)
    (disjoint_left.mpr fun _ ht hs => (mem_sdiff.mp (sub hs)).2 ht) card

theorem r_c4_book_odd_prime_power_affine_sub1_ge (q : ℕ) (pp : IsPrimePow q) (odd : Odd q) :
    Nonempty (C4BookGraph (q^2 - 1) ((q-1)^2)) := by
  have h := affine_book_size pp.one_lt
  have hq : 3 ≤ q := by have := pp.one_lt; have := Nat.odd_iff.mp odd; omega
  have : 1 < (q-1)^2 := by nlinarith [show 2 ≤ q-1 by omega]
  convert r_c4_book_odd_prime_power_secant_pole_k_ge q (q+1) pp odd (by omega) le_rfl using 2
    <;> omega

theorem r_c4_book_odd_prime_power_affine_ge (q : ℕ) (pp : IsPrimePow q) (odd : Odd q) :
    Nonempty (C4BookGraph (q^2) ((q-1)^2 + 1)) := by
  have := affine_book_size pp.one_lt
  have := Nat.le_self_pow (by decide : 2 ≠ 0) q
  convert r_c4_book_odd_prime_power_tangent_k_ge q (q+1) pp odd (by omega) le_rfl using 2
    <;> omega

namespace PolarityDeletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q r : ℕ}

private def squares (K : Type*) [Field K] [Fintype K] [DecidableEq K] :=
  (univ.erase 0 : Finset K).image (fun t => t^2)

private theorem square_count (h2 : (2 : K) ≠ 0) :
    2 * (squares K).card + 1 = Fintype.card K := by
  let U := (univ.erase 0 : Finset K)
  have f : ∀ b ∈ squares K, (U.filter fun a => a^2 = b).card = 2 := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    have ne := (mem_erase.mp ht).1
    have he : (U.filter fun a => a^2 = t^2) = {t,-t} := by
      ext a
      simp only [U, mem_filter, mem_erase, mem_univ, and_true, sq_eq_sq_iff_eq_or_eq_neg,
        mem_insert, mem_singleton]
      exact ⟨And.right, fun h => ⟨by rcases h with rfl | rfl <;> simp [ne], h⟩⟩
    rw [he, card_pair]
    intro e
    exact mul_ne_zero h2 ne (by linear_combination e)
  have count := card_eq_sum_card_fiberwise
    (show Set.MapsTo (fun a : K => a^2) U (squares K) from
      fun a ha => mem_image.mpr ⟨a,ha,rfl⟩)
  rw [sum_congr rfl f, sum_const, smul_eq_mul] at count
  have hc : U.card + 1 = Fintype.card K := by
    rw [show U = univ.erase 0 from rfl, card_erase_add_one (mem_univ _), card_univ]
  omega

private theorem zero_outside : (0 : K) ∈ (squares K)ᶜ := by
  simp [squares]

/-- Homogeneous representatives in the three charts. -/
def coords : Vertex K → K × K × K
  | none => (0,0,1)
  | some (.inl (a,b)) => (1,a,b)
  | some (.inr s) => (0,1,s)

def dot (x y : K × K × K) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

/-- In odd characteristic a linear change of coordinates takes the polarity
to orthogonality for the standard dot product. -/
theorem standard_dot (h2 : (2 : K) ≠ 0) :
    ∃ f : (K × K × K) ≃ₗ[K] (K × K × K), ∀ x y : Vertex K,
      y ∈ polar x ↔ dot (f (coords x)) (f (coords y)) = 0 := by
  let R := insert 0 (squares K)
  have root (a) (ha : a ∈ R) : ∃ t, t^2 = a := by
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨0,by simp⟩
    obtain ⟨t,_,ht⟩ := mem_image.mp ha
    exact ⟨t,ht⟩
  have pos : (R ∩ R.image (fun a => -1 - a)).Nonempty := by
    apply card_pos.mp
    have hc := card_union_add_card_inter R (R.image (fun a => -1 - a))
    have := card_le_univ (R ∪ R.image (fun a => -1 - a))
    rw [card_image_of_injective _ sub_right_injective] at hc
    have len : R.card = (squares K).card + 1 :=
      card_insert_of_notMem (mem_compl.mp zero_outside)
    have := square_count h2
    omega
  obtain ⟨a,ha⟩ := pos
  obtain ⟨b,hb,eq⟩ := mem_image.mp (mem_inter.mp ha).2
  obtain ⟨u,hu⟩ := root _ (mem_inter.mp ha).1
  obtain ⟨v,hv⟩ := root _ hb
  have norm : u^2 + v^2 = -1 := by linear_combination hu + hv - eq
  let f : (K × K × K) →ₗ[K] (K × K × K) :=
    { toFun := fun (x,y,z) => (u*(x+2*z)+2*v*y, v*(x+2*z)-2*u*y, x-2*z)
      map_add' := by rintro ⟨x,y,z⟩ ⟨a,b,c⟩; ext <;> simp <;> ring
      map_smul' := by rintro t ⟨x,y,z⟩; ext <;> simp <;> ring }
  let B := fun x y : K × K × K => x.1*y.2.2 + x.2.2*y.1 + x.2.1*y.2.1
  have form (x y) : dot (f x) (f y) = -(2*2) * B x y := by
    rcases x with ⟨x,t,z⟩
    rcases y with ⟨a,b,c⟩
    simp only [dot, f, LinearMap.coe_mk, AddHom.coe_mk, B]
    linear_combination ((x+2*z)*(a+2*c)+4*t*b) * norm
  have nz : -(2*2 : K) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2 h2)
  have inj : Function.Injective f := by
    intro x y he
    have same (z) : B x z = B y z := by
      apply mul_left_cancel₀ nz
      rw [← form, he, form]
    exact Prod.ext (by simpa [B] using same (0,0,1)) (Prod.ext
      (by simpa [B] using same (0,1,0)) (by simpa [B] using same (1,0,0)))
  refine ⟨LinearEquiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩, ?_⟩
  intro x y
  change _ ↔ dot (f _) (f _) = 0
  rw [form, mul_eq_zero, or_iff_right nz]
  rcases x with _ | (⟨a,b⟩ | s) <;> rcases y with _ | (⟨c,d⟩ | t) <;>
    simp [B, coords, polar, full, add_eq_zero_iff_eq_neg, add_comm, eq_comm] <;>
    constructor <;> rintro rfl <;> simp

private def column (b : K) : Vertex K := some (.inl (0, b / 2))

omit [Fintype K] [DecidableEq K] in
private theorem column_inj (h2 : (2 : K) ≠ 0) : Function.Injective (column (K := K)) := by
  intro a b e
  exact (div_left_inj' h2).mp (congrArg Prod.snd (Sum.inl.inj (Option.some.inj e)))

/-- The polar of an affine absolute point with parameter a meets this column at b = a². -/
private theorem column_hit (h2 : (2 : K) ≠ 0) {x : Vertex K} (abs : x ∈ polar x)
    {b : K} (hr : column b ∈ full x) : b ∈ squares K := by
  have bz : b ≠ 0 := by
    rintro rfl
    have ha : column (0 : K) ∈ polar (column 0) := by simp [column]
    exact (mem_red.mp hr).1 (independent abs ha (mem_red.mp hr).2).symm
  rcases x with _ | (⟨a,c⟩ | s)
  · simp [column, full] at hr
  · have hp := (mem_red.mp hr).2
    simp only [column, some_polar, affine_affine, mul_zero, add_zero] at hp
    rw [some_polar, affine_affine] at abs
    have he : a^2 = b := by linear_combination abs - 2 * hp + div_mul_cancel₀ b h2
    exact mem_image.mpr ⟨a, mem_erase.mpr ⟨fun h => bz (by rw [← he,h]; simp), mem_univ _⟩, he⟩
  · simp at abs

/-- After a tangent deletion, take a segment on a secant through the contact.
At most one of the removed affine points lies on another surviving absolute point's polar.
Any two vertices of degree q − 2 therefore have their unique common neighbor removed. -/
theorem tangent_secant (size : Fintype.card K = q) (h2 : (2 : K) ≠ 0)
    (hi : 2*r ≤ q+3) :
    Nonempty (C4BookGraph (q^2 - r) (q^2 - 2*q + 3 - r)) := by
  let B := insert 1 (squares K)ᶜ
  have one : (1 : K) ∈ squares K := mem_image.mpr ⟨1,by simp,one_pow _⟩
  have len : 2 * B.card = q + 3 := by
    unfold B
    rw [card_insert_of_notMem (by simpa using one), card_compl]
    have := square_count h2
    omega
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq (show r ≤ B.card by omega)
  let S := A.image column
  let T := polar (none : Vertex K)
  let D := T ∪ S
  let p := some (nucleus K)
  have incl : S ⊆ polar p := by
    intro z hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    simp [column, p, nucleus]
  have order : q^2 + q + 1 - D.card = q^2 - r := by
    have disj : Disjoint T S := by
      apply disjoint_left.mpr
      intro z ht hs
      obtain ⟨b,_,rfl⟩ := mem_image.mp hs
      simp [T, column, polar, full] at ht
    unfold D T S
    rw [card_union_of_disjoint disj, polar_card, card_image_of_injective _ (column_inj h2),
      card, size]
    omega
  apply shared_loss (d := q-1) size (column 1) order (by omega)
  intro x hx
  by_cases small : q ≤ (full x \ D).card + 1
  · exact .inl (by omega)
  right
  have bad : q ≤ (full x \ D).card + 2 ∧ column (1 : K) ∈ full x ∩ D := by
    have ne : x ≠ none := by rintro rfl; simp [D,T,polar] at hx
    have np : x ≠ p := by rintro rfl; simp [p,nucleus,D,T,polar,full] at hx
    have ht := loss ne (show T ⊆ polar none from Subset.rfl)
    have cap : (full x ∩ D).card ≤ 2 := two_losses ht (loss np incl)
    have hc := card_inter_add_card_sdiff (full x) D
    have := full_degree_min x
    refine ⟨by omega, ?_⟩
    have abs : x ∈ polar x := by
      by_contra hn
      rw [red_card, if_neg hn] at hc
      omega
    have hs : (full x ∩ S).Nonempty := by
      apply card_pos.mp
      unfold D at hc cap small
      rw [inter_union_distrib_left] at hc
      have := card_union_le (full x ∩ T) (full x ∩ S)
      omega
    obtain ⟨z,hz⟩ := hs
    obtain ⟨hr,hs⟩ := mem_inter.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    have eb := (mem_insert.mp (sub hb)).resolve_right
      (fun h => (mem_compl.mp h) (column_hit h2 abs hr))
    subst b
    exact mem_inter.mpr ⟨hr, mem_union_right _ hs⟩
  exact ⟨by omega, bad.2, by omega⟩

end PolarityDeletion

/-- A tangent followed by a selected secant segment saves one page over two tangents. -/
theorem r_c4_book_odd_prime_power_tangent_secant_ge (q r : ℕ) (pp : IsPrimePow q)
    (odd : Odd q) (hi : 2*r ≤ q+3) :
    Nonempty (C4BookGraph (q^2 - r) (q^2 - 2*q + 3 - r)) := by
  classical
  obtain ⟨K, _, _, size⟩ := field_of_order pp
  exact tangent_secant size (odd_field size odd) hi

namespace PolarityDeletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q k : ℕ}

/-- Nonsquare column parameters protect the surviving absolute points.
Opposite parameters are paired by polarity on the secant itself. -/
private theorem internal_secant (size : Fintype.card K = q) (h2 : (2 : K) ≠ 0)
    {A : Finset K} (zero : 0 ∈ A) (sub : A ⊆ (squares K)ᶜ) (len : A.card + 1 = k)
    {e : ℕ} (paired : ∀ a ∈ A, -a ∈ A ∨ e = 1) :
    Nonempty (C4BookGraph (q^2 + q - k) (q^2 - q - k + e)) := by
  let p := some (nucleus K)
  let S := insert none (A.image column)
  let D := insert p S
  have incl : S ⊆ polar p := by
    refine insert_subset_iff.mpr ⟨by simp [polar,p,nucleus], ?_⟩
    intro z hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    simp [column,p,nucleus]
  have order : q^2 + q + 1 - D.card = q^2 + q - k := by
    unfold D S
    rw [card_insert_of_notMem (by simp [column,p,nucleus]),
      card_insert_of_notMem (by simp [column]), card_image_of_injective _ (column_inj h2)]
    omega
  apply shared_loss (d := q) size p order (by omega)
  intro x hx
  by_cases high : q ≤ (full x \ D).card
  · exact .inl high
  unfold D at high
  have ne : x ≠ p := by rintro rfl; exact hx (mem_insert_self _ _)
  have cap := loss ne incl
  have hc := card_inter_add_card_sdiff (full x) D
  have hit : p ∈ full x := by
    by_contra hn
    unfold D at hc
    rw [inter_insert_of_notMem hn, red_card] at hc
    split at hc
    · rename_i abs
      have empty : full x ∩ S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hr,hs⟩ := mem_inter.mp hz
        rcases mem_insert.mp hs with rfl | hs
        · exact (mem_red.mp hr).1
            (independent abs (by simp [polar]) (mem_red.mp hr).2).symm
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
        exact mem_compl.mp (sub hb) (column_hit h2 abs hr)
      rw [empty,card_empty] at hc
      omega
    · omega
  have onLine := reciprocity.mp (mem_red.mp hit).2
  rcases x with _ | (⟨a,c⟩ | s)
  · simp [D,S] at hx
  · simp [p,nucleus] at onLine
    subst a
    have off : some (.inl (0,c)) ∉ polar (some (.inl (0,c))) := by
      intro h
      simp only [some_polar, affine_affine, zero_mul, add_zero, ← two_mul] at h
      have he := (mul_eq_zero.mp h).resolve_left h2
      have hz : column 0 ∈ A.image column := mem_image_of_mem column zero
      exact hx (mem_insert_of_mem (mem_insert_of_mem (by simpa [column,he] using hz)))
    unfold D at hc
    rw [red_card, if_neg off, inter_insert_of_mem hit] at hc
    have hc' := card_insert_le p (full (some (.inl (0,c))) ∩ S)
    have pos : (full (some (.inl (0,c))) ∩ S).Nonempty := card_pos.mp (by omega)
    obtain ⟨z,hz⟩ := pos
    obtain ⟨hr,hs⟩ := mem_inter.mp hz
    rcases mem_insert.mp hs with rfl | hs
    · simp [full] at hr
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    have he : e = 1 := by
      apply (paired b hb).resolve_left
      intro h
      have he := (mem_red.mp hr).2
      simp only [column, some_polar, affine_affine, zero_mul, add_zero] at he
      have eq : column (-b) = some (.inl (0,c)) := by
        simp [column, neg_div, eq_neg_of_add_eq_zero_left he]
      exact hx (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨_,h,eq⟩)))
    exact .inr ⟨by unfold D; omega, mem_inter.mpr ⟨hit,mem_insert_self _ _⟩, by omega⟩
  · simp [p,nucleus] at onLine

private theorem opposite_pairs (h2 : (2 : K) ≠ 0) (neg : IsSquare (-1 : K))
    (m : ℕ) (hm : 4*m + 1 ≤ Fintype.card K) :
    ∃ A : Finset K, 0 ∈ A ∧ A ⊆ (squares K)ᶜ ∧ A.card = 2*m+1 ∧ ∀ a ∈ A, -a ∈ A := by
  induction m with
  | zero => exact ⟨{0},by simp, singleton_subset_iff.mpr zero_outside, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨A,z,sub,len,pair⟩ := ih (by omega)
    have room : A.card < (squares K)ᶜ.card := by
      rw [card_compl]
      have := square_count h2
      omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((squares K)ᶜ \ A).card by
      rw [card_sdiff_of_subset sub]; omega)
    obtain ⟨ha,out⟩ := mem_sdiff.mp ha
    have na : -a ∉ A := fun h => out (by simpa using pair _ h)
    have ne : a ≠ -a := fun h => out (by
      rw [(mul_eq_zero.mp (show 2*a = 0 by linear_combination h)).resolve_left h2]; exact z)
    have negmem : -a ∈ (squares K)ᶜ := by
      apply mem_compl.mpr
      intro h
      obtain ⟨t,ht,he⟩ := mem_image.mp h
      obtain ⟨u,hu⟩ := neg
      have eq : (u*t)^2 = a := by rw [mul_pow, sq u, ← hu, he]; ring
      exact mem_compl.mp ha (mem_image.mpr ⟨u*t,mem_erase.mpr
        ⟨fun e => out (by rw [← eq,e]; simpa using z),mem_univ _⟩,eq⟩)
    refine ⟨insert a (insert (-a) A),mem_insert_of_mem (mem_insert_of_mem z),
      insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨negmem,sub⟩⟩,?_,?_⟩
    · rw [card_insert_of_notMem (by simp [ne,out]),card_insert_of_notMem na,len]
      omega
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simp
      rcases mem_insert.mp hb with rfl | hb
      · simp
      exact mem_insert_of_mem (mem_insert_of_mem (pair _ hb))

end PolarityDeletion

/-- Selecting internal points on a secant improves the page bound by one. -/
theorem r_c4_book_odd_prime_power_internal_secant_ge (q k : ℕ) (pp : IsPrimePow q)
    (odd : Odd q) (lo : 2 ≤ k) (hi : 2*k ≤ q+3) :
    Nonempty (C4BookGraph (q^2 + q - k) (q^2 - q - k + 1)) := by
  classical
  obtain ⟨K, _, _, size⟩ := field_of_order pp
  have h2 := odd_field size odd
  obtain ⟨A,z,sub,len⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (zero_outside (K := K)))
    (show ({0} : Finset K).card ≤ k-1 by simp; omega)
    (by rw [card_compl]; have := square_count h2; omega)
  exact internal_secant size h2 (singleton_subset_iff.mp z) sub (by omega) (fun _ _ => .inr rfl)

/-- When q ≡ 1 modulo 4, removing m opposite pairs of internal points
along with the three-point deletion attains the Li–Lin–Peng upper bound. -/
theorem r_c4_book_prime_power_paired_secant_exact (q m : ℕ) (pp : IsPrimePow q)
    (mod4 : q % 4 = 1) (hm : 4*m+1 ≤ q) :
    IsExactC4Book (q^2 - q - (2*m+2)) (q^2 + q - (2*m+1)) := by
  have odd := Nat.odd_iff.mpr (show q % 2 = 1 by omega)
  have hq : 4 ≤ q := by have := pp.one_lt; omega
  constructor
  · classical
    obtain ⟨K, _, _, size⟩ := field_of_order pp
    have h2 := odd_field size odd
    have neg : IsSquare (-1 : K) := by
      rw [FiniteField.isSquare_iff (odd_char size odd) (by simp),size]
      exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    obtain ⟨A,z,sub,len,pair⟩ := opposite_pairs h2 neg m (by omega)
    rw [Nat.sub_sub]
    exact internal_secant (e := 0) size h2 z sub (by omega) (fun a h => .inl (pair a h))
  · have := affine_book_size pp.one_lt
    convert r_c4_book_lilp_thm1 q (q-(2*m+1)) hq (by omega) using 2 <;> omega

/-! ## Exact values from three-point deletions -/

private theorem power9 : IsPrimePow 9 := (isPrimePow_nat_iff 9).mpr ⟨3,2,by decide,by decide,rfl⟩
private theorem power11 : IsPrimePow 11 := (show Nat.Prime 11 by decide).isPrimePow

theorem r_c4_b10_eq_19 : IsExactC4Book 10 19 :=
  r_c4_book_prime_power_sub2_exact 4 (by decide +kernel) (by decide)

theorem r_c4_b18_eq_29 : IsExactC4Book 18 29 :=
  r_c4_book_prime_power_sub2_exact 5 (by decide +kernel) (by decide)

theorem r_c4_b40_eq_55 : IsExactC4Book 40 55 :=
  r_c4_book_prime_power_sub2_exact 7 (by decide +kernel) (by decide)

theorem r_c4_b54_eq_71 : IsExactC4Book 54 71 :=
  r_c4_book_prime_power_sub2_exact 8 (by decide +kernel) (by decide)

theorem r_c4_b70_eq_89 : IsExactC4Book 70 89 :=
  r_c4_book_prime_power_sub2_exact 9 power9 (by decide)

theorem r_c4_b108_eq_131 : IsExactC4Book 108 131 :=
  r_c4_book_prime_power_sub2_exact 11 power11 (by decide)

theorem r_c4_b154_eq_181 : IsExactC4Book 154 181 :=
  r_c4_book_prime_power_sub2_exact 13 (by decide +kernel) (by decide)

/-! ## Bounds at order 9 -/

theorem r_c4_b69_ge_86 : Nonempty (C4BookGraph 85 69) :=
  r_c4_book_odd_prime_power_secant_pole_k_ge 9 5 power9 (by decide) (by decide) (by decide)

theorem r_c4_b69_ge_87 : Nonempty (C4BookGraph 86 69) :=
  r_c4_book_odd_prime_power_internal_secant_ge 9 4 power9 (by decide) (by decide) (by decide)

theorem r_c4_b69_le_88 : C4BookGraph 88 69 → False :=
  r_c4_book_lilp_thm1 9 7 (by decide) (by decide)

theorem r_c4_b68_eq_87 : IsExactC4Book 68 87 :=
  r_c4_book_prime_power_paired_secant_exact 9 1 power9 (by decide) (by decide)

theorem r_c4_b68_ge_85 : Nonempty (C4BookGraph 84 68) :=
  r_c4_book_odd_prime_power_secant_pole_k_ge 9 6 power9 (by decide) (by decide) (by decide)

theorem r_c4_b67_ge_84 : Nonempty (C4BookGraph 83 67) :=
  r_c4_book_odd_prime_power_secant_pole_k_ge 9 7 power9 (by decide) (by decide) (by decide)

theorem r_c4_b67_ge_85 : Nonempty (C4BookGraph 84 67) :=
  r_c4_book_odd_prime_power_internal_secant_ge 9 6 power9 (by decide) (by decide) (by decide)

theorem r_c4_b66_eq_85 : IsExactC4Book 66 85 :=
  r_c4_book_prime_power_paired_secant_exact 9 2 power9 (by decide) (by decide)

theorem r_c4_b66_ge_83 : Nonempty (C4BookGraph 82 66) :=
  r_c4_book_odd_prime_power_secant_pole_k_ge 9 8 power9 (by decide) (by decide) (by decide)

theorem r_c4_b65_ge_82 : Nonempty (C4BookGraph 81 65) :=
  r_c4_book_odd_prime_power_affine_ge 9 power9 (by decide)

theorem r_c4_b65_le_84 : C4BookGraph 84 65 → False :=
  r_c4_book_lilp_thm1 9 3 (by decide) (by decide)

theorem r_c4_b64_ge_81 : Nonempty (C4BookGraph 80 64) :=
  r_c4_book_odd_prime_power_affine_sub1_ge 9 power9 (by decide)

theorem r_c4_b64_le_83 : C4BookGraph 83 64 → False :=
  r_c4_book_lilp_thm1 9 2 (by decide) (by decide)

theorem r_c4_b63_ge_78 : Nonempty (C4BookGraph 77 63) :=
  r_c4_book_odd_prime_power_two_tangents_ge 9 4 power9 (by decide) (by decide) (by decide)

theorem r_c4_b63_ge_79 : Nonempty (C4BookGraph 78 63) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 9 3 power9 (by decide) (by decide)

theorem r_c4_b63_le_82 : C4BookGraph 82 63 → False :=
  r_c4_book_lilp_thm1 9 1 (by decide) (by decide)

theorem r_c4_b62_ge_77 : Nonempty (C4BookGraph 76 62) :=
  r_c4_book_odd_prime_power_two_tangents_ge 9 5 power9 (by decide) (by decide) (by decide)

theorem r_c4_b62_ge_78 : Nonempty (C4BookGraph 77 62) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 9 4 power9 (by decide) (by decide)

theorem r_c4_b62_le_81 : C4BookGraph 81 62 → False :=
  r_c4_book_lilp_thm1 9 0 (by decide) (by decide)

theorem r_c4_b61_ge_76 : Nonempty (C4BookGraph 75 61) :=
  r_c4_book_odd_prime_power_two_tangents_ge 9 6 power9 (by decide) (by decide) (by decide)

theorem r_c4_b61_ge_77 : Nonempty (C4BookGraph 76 61) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 9 5 power9 (by decide) (by decide)

theorem r_c4_b60_ge_75 : Nonempty (C4BookGraph 74 60) :=
  r_c4_book_odd_prime_power_two_tangents_ge 9 7 power9 (by decide) (by decide) (by decide)

theorem r_c4_b60_ge_76 : Nonempty (C4BookGraph 75 60) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 9 6 power9 (by decide) (by decide)

theorem r_c4_b59_ge_74 : Nonempty (C4BookGraph 73 59) :=
  r_c4_book_odd_prime_power_two_tangents_ge 9 8 power9 (by decide) (by decide) (by decide)

/-! ## Bounds at order 11 -/

theorem r_c4_b107_ge_128 : Nonempty (C4BookGraph 127 107) :=
  r_c4_book_odd_prime_power_secant_pole_k_ge 11 5 power11 (by decide) (by decide) (by decide)

theorem r_c4_b107_ge_129 : Nonempty (C4BookGraph 128 107) :=
  r_c4_book_odd_prime_power_internal_secant_ge 11 4 power11 (by decide) (by decide) (by decide)

theorem r_c4_b107_le_130 : C4BookGraph 130 107 → False :=
  r_c4_book_lilp_thm1 11 9 (by decide) (by decide)

theorem r_c4_b106_ge_128 : Nonempty (C4BookGraph 127 106) :=
  r_c4_book_odd_prime_power_internal_secant_ge 11 5 power11 (by decide) (by decide) (by decide)

theorem r_c4_b106_le_129 : C4BookGraph 129 106 → False :=
  r_c4_book_lilp_thm1 11 8 (by decide) (by decide)

theorem r_c4_b105_ge_127 : Nonempty (C4BookGraph 126 105) :=
  r_c4_book_odd_prime_power_internal_secant_ge 11 6 power11 (by decide) (by decide) (by decide)

theorem r_c4_b105_le_128 : C4BookGraph 128 105 → False :=
  r_c4_book_lilp_thm1 11 7 (by decide) (by decide)

theorem r_c4_b104_ge_126 : Nonempty (C4BookGraph 125 104) :=
  r_c4_book_odd_prime_power_internal_secant_ge 11 7 power11 (by decide) (by decide) (by decide)

theorem r_c4_b104_le_127 : C4BookGraph 127 104 → False :=
  r_c4_book_lilp_thm1 11 6 (by decide) (by decide)

theorem r_c4_b103_ge_124 : Nonempty (C4BookGraph 123 103) :=
  r_c4_book_odd_prime_power_secant_pole_k_ge 11 9 power11 (by decide) (by decide) (by decide)

theorem r_c4_b103_le_126 : C4BookGraph 126 103 → False :=
  r_c4_book_lilp_thm1 11 5 (by decide) (by decide)

theorem r_c4_b102_ge_123 : Nonempty (C4BookGraph 122 102) :=
  r_c4_book_odd_prime_power_secant_pole_k_ge 11 10 power11 (by decide) (by decide) (by decide)

theorem r_c4_b102_le_125 : C4BookGraph 125 102 → False :=
  r_c4_book_lilp_thm1 11 4 (by decide) (by decide)

theorem r_c4_b101_ge_122 : Nonempty (C4BookGraph 121 101) :=
  r_c4_book_odd_prime_power_affine_ge 11 power11 (by decide)

theorem r_c4_b101_le_124 : C4BookGraph 124 101 → False :=
  r_c4_book_lilp_thm1 11 3 (by decide) (by decide)

theorem r_c4_b100_ge_121 : Nonempty (C4BookGraph 120 100) :=
  r_c4_book_odd_prime_power_affine_sub1_ge 11 power11 (by decide)

theorem r_c4_b100_le_123 : C4BookGraph 123 100 → False :=
  r_c4_book_lilp_thm1 11 2 (by decide) (by decide)

theorem r_c4_b99_ge_119 : Nonempty (C4BookGraph 118 99) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 11 3 power11 (by decide) (by decide)

theorem r_c4_b99_le_122 : C4BookGraph 122 99 → False :=
  r_c4_book_lilp_thm1 11 1 (by decide) (by decide)

theorem r_c4_b98_ge_118 : Nonempty (C4BookGraph 117 98) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 11 4 power11 (by decide) (by decide)

theorem r_c4_b98_le_121 : C4BookGraph 121 98 → False :=
  r_c4_book_lilp_thm1 11 0 (by decide) (by decide)

theorem r_c4_b97_ge_117 : Nonempty (C4BookGraph 116 97) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 11 5 power11 (by decide) (by decide)

theorem r_c4_b96_ge_116 : Nonempty (C4BookGraph 115 96) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 11 6 power11 (by decide) (by decide)

theorem r_c4_b95_ge_115 : Nonempty (C4BookGraph 114 95) :=
  r_c4_book_odd_prime_power_tangent_secant_ge 11 7 power11 (by decide) (by decide)

theorem r_c4_b94_ge_113 : Nonempty (C4BookGraph 112 94) :=
  r_c4_book_odd_prime_power_two_tangents_ge 11 9 power11 (by decide) (by decide) (by decide)

theorem r_c4_b93_ge_112 : Nonempty (C4BookGraph 111 93) :=
  r_c4_book_odd_prime_power_two_tangents_ge 11 10 power11 (by decide) (by decide) (by decide)

theorem r_c4_b92_ge_111 : Nonempty (C4BookGraph 110 92) :=
  r_c4_book_odd_prime_power_two_tangents_ge 11 11 power11 (by decide) (by decide) (by decide)
