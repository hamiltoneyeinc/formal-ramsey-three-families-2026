import PentagonDeletion

open Finset Copies

variable {l m n s k : ℕ}

def Copies.merged (P : Pattern l) (G : CliqueGraph n s k) (x y : V l n) : Bool :=
  G.red x.2 y.2 || edge P x y

def RedClique (P : Pattern l) (G : CliqueGraph n s k) (S : Finset (V l n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → merged P G x y = true

def AntiHeptagonEdges (R : Fin n → Fin n → Bool) (v : Fin 7 → Fin n) : Prop :=
  StrictMono v ∧ ∀ a b : Fin 7, a ≠ b → a + 1 ≠ b → b + 1 ≠ a → R (v a) (v b) = true

def AntiHeptagon (G : CliqueGraph n 4 k) := AntiHeptagonEdges G.red

def antiHeptRot (r : Fin 5) (v : Fin 7 → Fin n) : Finset (V 5 n) :=
  univ.image fun j => (r + Fin.ofNat 5 j.val, v j)

def AntiHeptagonHittingSet (G : CliqueGraph n 4 k) (H : Finset (V 5 n)) : Prop :=
  ∀ v, AntiHeptagon G v → ∀ r : Fin 5, ∃ j : Fin 7, (r + Fin.ofNat 5 j.val, v j) ∈ H

def AntiHeptagonFree (G : CliqueGraph n 4 k) : Prop := ¬ ∃ v, AntiHeptagon G v

def OctaObs (G : CliqueGraph n 4 k) (v : Fin 8 → Fin n) : Prop :=
  StrictMono v ∧ ∀ a b : Fin 8, a < b → (b.val - a.val) % 3 ≠ 1 → G.red (v a) (v b) = true

def octaRot (b : Fin 2) (r : Fin 3) (v : Fin 8 → Fin n) : Finset (V 6 n) :=
  univ.image fun j => (Pentagon.layer b (r + Fin.ofNat 3 j.val), v j)

def OctaHittingSet (G : CliqueGraph n 4 k) (H : Finset (V 6 n)) : Prop :=
  ∀ v, OctaObs G v → ∀ b r, ∃ j : Fin 8, (Pentagon.layer b (r + Fin.ofNat 3 j.val), v j) ∈ H

def OctaFree (G : CliqueGraph n 4 k) : Prop := ¬ ∃ v, OctaObs G v

private theorem noNewTriangle (P : Pattern l) (x y z : V l n)
    (a : edge P x y) (b : edge P x z) (c : edge P y z) : False := by
  have sorted (u v w : V l n) (h : u.2 ≤ v.2) (g : v.2 ≤ w.2)
      (r : edge P u v) (t : edge P u w) (q : edge P v w) : False := by
    obtain ⟨s₀,s₁,s₂,s₃⟩ := P.free u.1 v.1 w.1
    simp only [edge, not_lt.mpr h, not_lt.mpr g, not_lt.mpr (h.trans g), if_false] at r t q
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
  have a' := (Copies.flip P y x).trans a
  have b' := (Copies.flip P z x).trans b
  have c' := (Copies.flip P z y).trans c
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

/-- Two lifts of the same label force every other label into its neighbourhood. -/
private theorem distinct (P : Pattern l) (G : CliqueGraph n s k)
    (S : Finset (V l n)) (hs : S.card = m) (h : RedClique P G S)
    (exclude : ∀ u ∈ S, ∀ T ⊆ S, T.card = m - 2 → RedClique P G T →
      (∀ x ∈ T, G.red u.2 x.2) → False) : Set.InjOn Prod.snd (S : Set (V l n)) := by
  intro u hu v hv e
  change u.2 = v.2 at e
  by_contra d
  have uv := h u hu v hv d
  simp only [merged, e, G.loopless, Bool.false_or] at uv
  let T := (S.erase u).erase v
  have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  apply exclude u hu T sub _ (fun x hx y hy => h x (sub hx) y (sub hy))
  · intro x hx
    obtain ⟨xv,hx⟩ := mem_erase.mp hx
    obtain ⟨xu,hx⟩ := mem_erase.mp hx
    have a := h u hu x hx xu.symm
    have b := h v hv x hx xv.symm
    by_contra! p
    simp [merged, ← e, p] at a b
    exact noNewTriangle P u v x uv a b
  · unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm d,hv⟩), card_erase_of_mem hu, hs]
    omega

private theorem sortedLabels (P : Pattern l) (G : CliqueGraph n s k)
    (S : Finset (V l n)) (hs : S.card = m) (h : RedClique P G S)
    (inj : Set.InjOn Prod.snd (S : Set (V l n))) :
    ∃ (v : Fin m → Fin n) (c : Fin m → Fin l), StrictMono v ∧
      (∀ i, (c i, v i) ∈ S) ∧
      ∀ i j, i < j → (G.red (v i) (v j) || P.arc (c i) (c j)) = true := by
  let B := S.image Prod.snd
  have hb : B.card = m := (card_image_iff.mpr inj).trans hs
  let v := B.orderEmbOfFin hb
  have lift (i : Fin m) : ∃ a : Fin l, (a, v i) ∈ S := by
    obtain ⟨⟨a,x⟩,ha,r⟩ := mem_image.mp (B.orderEmbOfFin_mem hb i)
    exact ⟨a,by rw [← show x = v i from r]; exact ha⟩
  choose c hc using lift
  refine ⟨v,c,v.strictMono,hc,fun i j lt => ?_⟩
  have d := v.strictMono lt
  simpa [merged,edge,d] using h _ (hc i) _ (hc j) (fun q => d.ne (congrArg Prod.snd q))

private def three (P : Pattern l) (a b c : Fin l) :=
  P.arc a b || P.arc a c || P.arc b c

private def four (P : Pattern l) (a b c d : Fin l) :=
  three P a b c || P.arc a d || P.arc b d || P.arc c d

private def TriangleFreeOn (G : CliqueGraph n s k) (S : Finset (V l n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.red x.2 y.2 → G.red x.2 z.2 → G.red y.2 z.2 → False

/-- After sorting, every triple above a triangle-free set needs a pattern edge. -/
private theorem noSmallClique (P : Pattern l) (G : CliqueGraph n s k)
    (S : Finset (V l n)) (hs : S.card = m) (h : RedClique P G S)
    (free : TriangleFreeOn G S) (hm : 5 ≤ m)
    (impossible : ∀ c : Fin m → Fin l,
      (∀ i j t, i < j → j < t → three P (c i) (c j) (c t)) → False) : False := by
  have inj : Set.InjOn Prod.snd (S : Set (V l n)) := by
    apply distinct P G S hs h
    intro u hu T sub ht red old
    have fresh (x) (hx : x ∈ T) (y) (hy : y ∈ T) (d : x ≠ y) : edge P x y :=
      (Bool.or_eq_true_iff.mp (red x hx y hy d)).resolve_left
        (free u hu x (sub hx) y (sub hy) (old x hx) (old y hy))
    obtain ⟨A,sub',hc⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp hc
    have hx : x ∈ T := sub' (by simp)
    have hy : y ∈ T := sub' (by simp)
    have hz : z ∈ T := sub' (by simp)
    exact noNewTriangle P x y z (fresh _ hx _ hy xy) (fresh _ hx _ hz xz) (fresh _ hy _ hz yz)
  obtain ⟨v,c,_,hc,pair⟩ := sortedLabels P G S hs h inj
  apply impossible c
  intro i j t ij jt
  by_contra! bad
  simp [three] at bad
  obtain ⟨⟨p,q⟩,r⟩ := bad
  exact free _ (hc i) _ (hc j) _ (hc t) (by simpa [p] using pair i j ij)
    (by simpa [q] using pair i t (ij.trans jt)) (by simpa [r] using pair j t jt)

private theorem noOldFour (G : CliqueGraph n 4 k) (a b c d : Fin n)
    (ab : G.red a b) (ac : G.red a c) (ad : G.red a d)
    (bc : G.red b c) (bd : G.red b d) (cd : G.red c d) : False := by
  have ne : ∀ u v, G.red u v → u ≠ v := by
    rintro u _ h rfl
    simp [G.loopless] at h
  apply G.noRed {a,b,c,d} (by
    simp [ne a b ab, ne a c ac, ne a d ad, ne b c bc, ne b d bd, ne c d cd])
  simp [ab, ac, ad, bc, bd, cd, (G.symm b a).trans ab, (G.symm c a).trans ac,
    (G.symm d a).trans ad, (G.symm c b).trans bc, (G.symm d b).trans bd, (G.symm d c).trans cd]

private theorem sortedLarge (P : Pattern l) (G : CliqueGraph n 4 k)
    (S : Finset (V l n)) (hs : S.card = m) (h : RedClique P G S) (hm : 7 ≤ m)
    (impossible : ∀ c : Fin (m-2) → Fin l,
      (∀ i j t, i < j → j < t → three P (c i) (c j) (c t)) → False) :
    Set.InjOn Prod.snd (S : Set (V l n)) ∧
    ∃ (v : Fin m → Fin n) (c : Fin m → Fin l), StrictMono v ∧
      (∀ i, (c i, v i) ∈ S) ∧
      (∀ i j, i < j → P.arc (c i) (c j) = false → G.red (v i) (v j)) ∧
      (∀ i j t u, i < j → j < t → t < u → four P (c i) (c j) (c t) (c u)) := by
  have inj : Set.InjOn Prod.snd (S : Set (V l n)) := by
    apply distinct P G S hs h
    intro w _ T _ ht red old
    refine noSmallClique P G T ht red ?_ (by omega) impossible
    intro x hx y hy z hz
    exact noOldFour G _ _ _ _ (old x hx) (old y hy) (old z hz)
  obtain ⟨v,c,hv,hc,pair⟩ := sortedLabels P G S hs h inj
  have forced (i j) (lt : i < j) (e : P.arc (c i) (c j) = false) : G.red (v i) (v j) := by
    simpa [e] using pair i j lt
  refine ⟨inj,v,c,hv,hc,forced,?_⟩
  intro i j t u ij jt tu
  by_contra! bad
  simp [four,three] at bad
  obtain ⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩ := bad
  exact noOldFour G _ _ _ _ (forced i j ij a) (forced i t (ij.trans jt) b)
    (forced i u (ij.trans (jt.trans tu)) e) (forced j t jt d) (forced j u (jt.trans tu) f)
    (forced t u tu g)

section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Only triples and quadruples ending at the newly added label need to be tested. -/
private theorem enum5 : ∀ a b c : Fin 5,
    (three five a b c) →
    ∀ d : Fin 5,
    (three five a b d && three five a c d && three five b c d) →
    ∀ e : Fin 5,
    (three five a b e && three five a c e && three five a d e && three five b c e &&
      three five b d e && three five c d e) →
    False := by
  decide +kernel

private theorem enum6 : ∀ a b c : Fin 6,
    (three six a b c) →
    ∀ d : Fin 6,
    (three six a b d && three six a c d && three six b c d) →
    ∀ e : Fin 6,
    (three six a b e && three six a c e && three six a d e && three six b c e &&
      three six b d e && three six c d e) →
    ∀ f : Fin 6,
    (three six a b f && three six a c f && three six a d f && three six a e f &&
      three six b c f && three six b d f && three six b e f && three six c d f &&
      three six c e f && three six d e f) →
    False := by
  decide +kernel

private theorem impossibleFive (c : Fin 5 → Fin 5)
    (h : ∀ i j t, i < j → j < t → three five (c i) (c j) (c t)) : False := by
  apply enum5 (c 0) (c 1) (c 2) (h _ _ _ (by decide) (by decide)) (c 3) _ (c 4)
  all_goals
    simp only [Bool.and_eq_true]
    repeat' first | apply And.intro | exact h _ _ _ (by decide) (by decide)

private theorem impossibleSix (c : Fin 6 → Fin 6)
    (h : ∀ i j t, i < j → j < t → three six (c i) (c j) (c t)) : False := by
  apply enum6 (c 0) (c 1) (c 2) (h _ _ _ (by decide) (by decide)) (c 3) _ (c 4) _ (c 5)
  all_goals
    simp only [Bool.and_eq_true]
    repeat' first | apply And.intro | exact h _ _ _ (by decide) (by decide)

private def extend4 (P : Pattern l) (a b c d x : Fin l) :=
  four P a b c x && four P a b d x && four P a c d x && four P b c d x

private def extend5 (P : Pattern l) (a b c d e x : Fin l) :=
  extend4 P a b c d x && four P a b e x && four P a c e x && four P a d e x &&
    four P b c e x && four P b d e x && four P c d e x

private def extend6 (P : Pattern l) (a b c d e f x : Fin l) :=
  extend5 P a b c d e x && four P a b f x && four P a c f x && four P a d f x &&
    four P a e f x && four P b c f x && four P b d f x && four P b e f x &&
    four P c d f x && four P c e f x && four P d e f x

private def extend7 (P : Pattern l) (a b c d e f g x : Fin l) :=
  extend6 P a b c d e f x && four P a b g x && four P a c g x && four P a d g x &&
    four P a e g x && four P a f g x && four P b c g x && four P b d g x &&
    four P b e g x && four P b f g x && four P c d g x && four P c e g x &&
    four P c f g x && four P d e g x && four P d f g x && four P e f g x

private theorem enum7 : ∀ a b c d, four five a b c d →
    ∀ e, extend4 five a b c d e → ∀ f, extend5 five a b c d e f →
    ∀ g, extend6 five a b c d e f g →
    b = a + 1 ∧ c = a + 2 ∧ d = a + 3 ∧ e = a + 4 ∧ f = a ∧ g = a + 1 := by
  decide +kernel

open Pentagon (layer) in
private theorem enum8 : ∀ a b c d, four six a b c d →
    ∀ e, extend4 six a b c d e → ∀ f, extend5 six a b c d e f →
    ∀ g, extend6 six a b c d e f g → ∀ h, extend7 six a b c d e f g h →
    a = layer (block a) (pos a) ∧ b = layer (block a) (pos a + 1) ∧
    c = layer (block a) (pos a + 2) ∧ d = a ∧ e = b ∧ f = c ∧ g = a ∧ h = b := by
  decide +kernel

private theorem pattern7 (c : Fin 7 → Fin 5)
    (h : ∀ i j t u, i < j → j < t → t < u → four five (c i) (c j) (c t) (c u)) :
    ∀ i, c i = c 0 + Fin.ofNat 5 i.val := by
  refine (fun q => ?_) (enum7 (c 0) (c 1) (c 2) (c 3) (h _ _ _ _ (by decide) (by decide) (by decide))
    (c 4) ?_ (c 5) ?_ (c 6) ?_)
  · obtain ⟨b,d,e,f,g,j⟩ := q
    have zero : ∀ x : Fin 5, x = x + 0 := by decide
    intro i
    fin_cases i
    · exact zero _
    · exact b
    · exact d
    · exact e
    · exact f
    · exact g.trans (zero _)
    · exact j
  all_goals
    simp only [extend6, extend5, extend4, Bool.and_eq_true]
    repeat' first | apply And.intro | exact h _ _ _ _ (by decide) (by decide) (by decide)

private theorem pattern8 (c : Fin 8 → Fin 6)
    (h : ∀ i j t u, i < j → j < t → t < u → four six (c i) (c j) (c t) (c u)) :
    ∀ i, c i = Pentagon.layer (block (c 0)) (pos (c 0) + Fin.ofNat 3 i.val) := by
  refine (fun q => ?_) (enum8 (c 0) (c 1) (c 2) (c 3) (h _ _ _ _ (by decide) (by decide) (by decide))
    (c 4) ?_ (c 5) ?_ (c 6) ?_ (c 7) ?_)
  · obtain ⟨_,b,d,e,f,g,j,t⟩ := q
    have a : ∀ x, x = Pentagon.layer (block x) (pos x + 0) := by decide
    intro i
    fin_cases i
    · exact a _
    · exact b
    · exact d
    · exact e.trans (a _)
    · exact f.trans b
    · exact g.trans d
    · exact j.trans (a _)
    · exact t.trans b
  all_goals
    simp only [extend7, extend6, extend5, extend4, Bool.and_eq_true]
    repeat' first | apply And.intro | exact h _ _ _ _ (by decide) (by decide) (by decide)

end

private theorem placementCard {v : Fin m → Fin n} (hv : StrictMono v) (c : Fin m → Fin l) :
    (univ.image fun i => (c i, v i)).card = m := by
  rw [card_image_of_injective, card_fin]
  exact fun _ _ e => hv.injective (congrArg Prod.snd e)

private theorem uniquePlacement {ι : Type} (S : Finset (V l n)) (hs : S.card = m)
    (inj : Set.InjOn Prod.snd (S : Set (V l n)))
    (copy : ι → Fin m → Fin l) (sep : ∀ a b, (∀ i, copy a i = copy b i) → a = b)
    (obs : (Fin m → Fin n) → Prop) (mono : ∀ v, obs v → StrictMono v)
    (v : Fin m → Fin n) (hv : obs v) (a : ι) (ha : ∀ i, (copy a i, v i) ∈ S) :
    ∃! w, obs w ∧ ∃! b, S = univ.image fun i => (copy b i, w i) := by
  have hb : (S.image Prod.snd).card = m := (card_image_iff.mpr inj).trans hs
  have ordered (w) (hw : obs w) (b : ι) (e : S = univ.image fun i => (copy b i, w i)) :
      w = v := by
    refine (orderEmbOfFin_unique hb (f := w) ?_ (mono w hw)).trans
      (orderEmbOfFin_unique hb (f := v) (fun i => mem_image_of_mem _ (ha i)) (mono v hv)).symm
    intro i
    apply mem_image.mpr
    exact ⟨(copy b i,w i),e.symm ▸ mem_image_of_mem _ (mem_univ i),rfl⟩
  refine ⟨v,⟨hv,a,?_,?_⟩,?_⟩
  · apply Eq.symm
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => ha i) ?_
    rw [placementCard (mono v hv),hs]
  · intro b e
    apply sep
    intro i
    have mem : (copy b i,v i) ∈ S := by rw [e]; exact mem_image_of_mem _ (mem_univ i)
    exact congrArg Prod.fst (inj mem (ha i) rfl)
  · rintro w ⟨hw,b,e,_⟩
    exact ordered w hw b e

private theorem fiveArc : ∀ (r : Fin 5) (i j : Fin 7), i < j →
    (five.arc (r + Fin.ofNat 5 i.val) (r + Fin.ofNat 5 j.val) = true ↔
      i + 1 = j ∨ j + 1 = i) := by decide +kernel

open Pentagon (layer) in
private theorem sixArc : ∀ b (r : Fin 3) (i j : Fin 8), i < j →
    (six.arc (layer b (r + Fin.ofNat 3 i.val)) (layer b (r + Fin.ofNat 3 j.val)) = true ↔
      (j.val - i.val) % 3 = 1) := by decide +kernel

theorem red_k7_unique_anti_heptagon_rotation (G : CliqueGraph n 4 k)
    (S : Finset (V 5 n)) (hs : S.card = 7) (h : RedClique five G S) :
    Set.InjOn Prod.snd (S : Set (V 5 n)) ∧
    ∃! v, AntiHeptagon G v ∧ ∃! r, S = antiHeptRot r v := by
  obtain ⟨inj,v,c,hv,hc,old,cover⟩ := sortedLarge five G S hs h (by decide) impossibleFive
  have pat := pattern7 c cover
  have forced (i j : Fin 7) (lt : i < j) (a : i + 1 ≠ j) (b : j + 1 ≠ i) :
      G.red (v i) (v j) := by
    apply old i j lt
    rw [pat i,pat j]
    exact Bool.eq_false_of_not_eq_true fun e => (fiveArc _ i j lt |>.mp e).elim a b
  refine ⟨inj, uniquePlacement S hs inj (fun r i => r + Fin.ofNat 5 i.val)
    ?_ (AntiHeptagon G) (fun _ q => q.1) v ⟨hv,?_⟩ (c 0) ?_⟩
  · intro a b eq
    exact (show ∀ x y : Fin 5, x + 0 = y + 0 → x = y by decide) a b (eq 0)
  · intro i j d a b
    rcases lt_or_gt_of_ne d with lt|lt
    · exact forced i j lt a b
    exact (G.symm _ _).trans (forced j i lt b a)
  · intro i
    rw [← pat i]
    exact hc i

theorem red_k8_unique_octa_rotation (G : CliqueGraph n 4 k)
    (S : Finset (V 6 n)) (hs : S.card = 8) (h : RedClique six G S) :
    Set.InjOn Prod.snd (S : Set (V 6 n)) ∧
    ∃! v, OctaObs G v ∧ ∃! p : Fin 2 × Fin 3, S = octaRot p.1 p.2 v := by
  obtain ⟨inj,v,c,hv,hc,old,cover⟩ := sortedLarge six G S hs h (by decide) impossibleSix
  have pat := pattern8 c cover
  refine ⟨inj, uniquePlacement S hs inj
    (fun (p : Fin 2 × Fin 3) i => Pentagon.layer p.1 (p.2 + Fin.ofNat 3 i.val))
    ?_ (OctaObs G) (fun _ q => q.1) v ⟨hv,?_⟩ (block (c 0),pos (c 0)) ?_⟩
  · rintro ⟨b,r⟩ ⟨d,t⟩ eq
    exact (show ∀ b r d t, Pentagon.layer b (r + 0) = Pentagon.layer d (t + 0) →
      (b,r) = (d,t) by decide) b r d t (eq 0)
  · intro i j lt a
    apply old i j lt
    rw [pat i,pat j]
    exact Bool.eq_false_of_not_eq_true fun e => a ((sixArc _ _ _ _ lt).mp e)
  · intro i
    exact (pat i) ▸ hc i

private theorem placementClique (P : Pattern l) (G : CliqueGraph n s k)
    (v : Fin m → Fin n) (c : Fin m → Fin l) (hv : StrictMono v)
    (h : ∀ i j, i < j → P.arc (c i) (c j) = false → G.red (v i) (v j)) :
    (univ.image fun i => (c i, v i)).card = m ∧
      RedClique P G (univ.image fun i => (c i, v i)) := by
  have pair (i j) (lt : i < j) : merged P G (c i,v i) (c j,v j) := by
    apply Bool.or_eq_true_iff.mpr
    apply or_iff_not_imp_right.mpr
    intro e
    exact h i j lt (by simpa [edge,hv lt] using e)
  refine ⟨placementCard hv c,?_⟩
  intro x hx y hy d
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => d (e ▸ rfl)) with lt|lt
  · exact pair i j lt
  unfold merged
  rw [G.symm, Copies.flip]
  exact pair j i lt

theorem antiHeptRot_red_k7 (G : CliqueGraph n 4 k) (v : Fin 7 → Fin n)
    (h : AntiHeptagon G v) (r : Fin 5) :
    (antiHeptRot r v).card = 7 ∧ RedClique five G (antiHeptRot r v) := by
  refine placementClique five G v (fun i => r + Fin.ofNat 5 i.val) h.1 ?_
  intro i j lt e
  have q := (fiveArc r i j lt).not.mp (fun h => Bool.false_ne_true (e.symm.trans h))
  exact h.2 i j lt.ne (fun a => q (.inl a)) (fun b => q (.inr b))

theorem octaRot_red_k8 (G : CliqueGraph n 4 k) (v : Fin 8 → Fin n)
    (h : OctaObs G v) (b : Fin 2) (r : Fin 3) :
    (octaRot b r v).card = 8 ∧ RedClique six G (octaRot b r v) := by
  refine placementClique six G v (fun i => Pentagon.layer b (r + Fin.ofNat 3 i.val)) h.1 ?_
  intro i j lt e
  exact h.2 i j lt ((sixArc b r i j lt).not.mp (fun h => Bool.false_ne_true (e.symm.trans h)))

private def BlueBound (P : Pattern l) (n k : ℕ) : Prop :=
  ∀ T : Finset (V l n), (T.image Prod.snd).card < k →
    (∀ x ∈ T, ∀ y ∈ T, edge P x y = false) → T.card < k + 3

/-- A doubled label uses consecutive copies. At most three labels can be doubled. -/
private theorem fiveBlue : BlueBound five n k := by
  intro T small blue
  let B := T.image Prod.snd
  let F (x : Fin n) := T.filter (fun v => v.2 = x)
  let D := B.filter (fun x => 1 < (F x).card)
  have size (x) : (F x).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
    have tie (u v) (hu : u ∈ F x) (hv : v ∈ F x) : five.tie u.1 v.1 = false := by
      obtain ⟨hu,eu⟩ := mem_filter.mp hu
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      simpa [edge,eu,ev] using blue u hu v hv
    have ne (u v) (hu : u ∈ F x) (hv : v ∈ F x) (d : u ≠ v) : u.1 ≠ v.1 :=
      fun e => d (Prod.ext e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
    have cap : ∀ i j t, i ≠ j → i ≠ t → j ≠ t → five.tie i j = false →
        five.tie i t = false → five.tie j t = false → False := by decide
    exact cap _ _ _ (ne _ _ ha hb ab) (ne _ _ ha hc ac) (ne _ _ hb hc bc)
      (tie _ _ ha hb) (tie _ _ ha hc) (tie _ _ hb hc)
  have limit : D.card ≤ 3 := by
    by_contra! large
    obtain ⟨A,sub,ha⟩ := exists_subset_card_eq (show 4 ≤ D.card from large)
    let f := A.orderEmbOfFin ha
    have pair (x) (hx : x ∈ D) : ∃ i : Fin 5, (i,x) ∈ T ∧ (i+1,x) ∈ T := by
      obtain ⟨⟨i,u⟩,hi,⟨j,v⟩,hj,d⟩ := one_lt_card.mp (mem_filter.mp hx).2
      obtain ⟨hi,eu⟩ := mem_filter.mp hi
      obtain ⟨hj,ev⟩ := mem_filter.mp hj
      change u = x at eu
      change v = x at ev
      subst u v
      have adj : ∀ i j, i ≠ j → five.tie i j = false → i + 1 = j ∨ j + 1 = i := by decide
      rcases adj i j (fun e => d (Prod.ext e rfl)) (by simpa [edge] using blue _ hi _ hj) with e|e
      · exact ⟨i,hi,e.symm ▸ hj⟩
      · exact ⟨j,hj,e.symm ▸ hi⟩
    choose g hg using fun i => pair (f i) (sub (A.orderEmbOfFin_mem ha i))
    let ok := fun i j => !five.arc i j && !five.arc (i+1) j && !five.arc i (j+1)
    have step (i j : Fin 4) (lt : i < j) : ok (g i) (g j) := by
      have diff (a b : Fin 5) (p : (a,f i) ∈ T) (q : (b,f j) ∈ T) : five.arc a b = false := by
        simpa [edge,f.strictMono lt] using blue _ p _ q
      simp [ok,diff _ _ (hg i).1 (hg j).1,diff _ _ (hg i).2 (hg j).1,diff _ _ (hg i).1 (hg j).2]
    have impossible : ∀ a b c d, ok a b → ok a c → ok a d → ok b c → ok b d → ok c d → False := by
      unfold ok
      decide +kernel
    exact impossible _ _ _ _ (step 0 1 (by decide)) (step 0 2 (by decide)) (step 0 3 (by decide))
      (step 1 2 (by decide)) (step 1 3 (by decide)) (step 2 3 (by decide))
  have total : T.card ≤ B.card + D.card := by
    calc
      T.card = ∑ x ∈ B, (F x).card :=
        card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ hx => mem_image_of_mem _ hx)
      _ ≤ ∑ x ∈ B, (1 + if 1 < (F x).card then 1 else 0 : ℕ) := by
        refine sum_le_sum fun x _ => ?_
        have := size x
        split <;> omega
      _ = _ := by simp [D,sum_add_distrib,sum_boole]
  change B.card < k at small
  omega

/-- Compress the labels in their original order to an edgeless graph of order less than k. -/
private theorem sixBlue (hk : 4 ≤ k) : BlueBound six n k := by
  intro T small blue
  let B := T.image Prod.snd
  let E : CliqueGraph B.card 3 k :=
    { red := fun _ _ => false
      loopless := fun _ => rfl
      symm := fun _ _ => rfl
      noRed := by
        intro S hs red
        obtain ⟨a,ha,b,hb,d⟩ := one_lt_card.mp (show 1 < S.card by omega)
        exact Bool.false_ne_true (red a ha b hb d)
      noBlue := by
        intro S hs _
        have := card_le_univ S
        rw [Fintype.card_fin,hs] at this
        exact (not_le.mpr small) this }
  let rank := (B.orderIsoOfFin rfl).symm
  let label (x : T) : B := ⟨x.val.2,mem_image_of_mem _ x.property⟩
  let f : T ↪ V 6 B.card :=
    ⟨fun x => (x.val.1,rank (label x)), by
      intro x y e
      obtain ⟨a,b⟩ := Prod.mk.inj e
      exact Subtype.ext (Prod.ext a (congrArg Subtype.val (rank.injective b)))⟩
  have bound := blue_clique_bound_induced E hk f univ (by
    intro x _ y _ _
    have lt (u v : T) : (f u).2 < (f v).2 ↔ u.val.2 < v.val.2 := rank.lt_iff_lt
    change (false || edge six (f x) (f y)) = false
    have first (u : T) : (f u).1 = u.val.1 := rfl
    simpa only [Bool.false_or,edge,lt,first] using blue _ x.property _ y.property)
  simpa only [card_univ,Fintype.card_coe] using bound

private theorem deleteCopies (P : Pattern l) (G : CliqueGraph n s k)
    (bound : BlueBound P n k) (H : Finset (V l n))
    (hit : ∀ S : Finset (V l n), S.card = m → RedClique P G S → ∃ x ∈ S, x ∈ H) :
    Nonempty (CliqueGraph (l * n - H.card) m (k + 3)) := by
  have count : (Hᶜ : Finset (V l n)).card = l * n - H.card := by
    rw [card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  let e := (equivFinOfCardEq count).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype _)
  have lift (S : Finset (Fin (l * n - H.card))) {color : Bool}
      (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → merged P G (f x) (f y) = color) :
      ∀ x ∈ S.map f, ∀ y ∈ S.map f, x ≠ y → merged P G x y = color := by
    intro x hx y hy d
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact h u hu v hv (fun q => d (congrArg f q))
  refine ⟨{ red := fun x y => merged P G (f x) (f y)
            loopless := fun x => by simp [merged,edge,G.loopless,P.diag]
            symm := fun x y => by unfold merged; rw [G.symm,Copies.flip]
            noRed := ?_
            noBlue := ?_ }⟩
  · intro S hs red
    obtain ⟨x,hx,del⟩ := hit (S.map f) ((card_map f).trans hs) (lift S red)
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact mem_compl.mp (e u).property del
  · intro S hs blue
    let T := S.map f
    have h := lift S blue
    apply (ne_of_lt (bound T ?_ ?_)) ((card_map f).trans hs)
    · by_contra! hle
      obtain ⟨B,hb,hc⟩ := exists_subset_card_eq hle
      apply G.noBlue B hc
      intro x hx y hy d
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (hb hx)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (hb hy)
      exact (Bool.or_eq_false_iff.mp (h u hu v hv (fun q => d (congrArg Prod.snd q)))).1
    · intro x hx y hy
      by_cases d : x = y
      · simp [edge,d,P.diag]
      exact (Bool.or_eq_false_iff.mp (h x hx y hy d)).2

theorem r_7_k_add_3_anti_heptagon_deletion (k n : ℕ) (G : CliqueGraph n 4 k)
    (H : Finset (V 5 n)) (hH : AntiHeptagonHittingSet G H) :
    Nonempty (CliqueGraph (5 * n - H.card) 7 (k + 3)) := by
  apply deleteCopies five G fiveBlue H
  intro S hs red
  obtain ⟨v,⟨obs,r,rfl,_⟩,_⟩ := (red_k7_unique_anti_heptagon_rotation G S hs red).2
  obtain ⟨i,hi⟩ := hH v obs r
  exact ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩

theorem r_7_k_add_3_five_copy_anti_heptagon_free (k n : ℕ) (G : CliqueGraph n 4 k)
    (hfree : AntiHeptagonFree G) : Nonempty (CliqueGraph (5 * n) 7 (k + 3)) :=
  r_7_k_add_3_anti_heptagon_deletion k n G ∅ fun v h => (hfree ⟨v,h⟩).elim

theorem r_6_k_add_3_six_copy (k n : ℕ) (hk : 4 ≤ k) (h : Nonempty (CliqueGraph n 3 k)) :
    Nonempty (CliqueGraph (6 * n) 6 (k + 3)) := by
  obtain ⟨G⟩ := h
  refine deleteCopies six G (sixBlue hk) ∅ (m := 6) ?_
  intro S hs red
  exfalso
  refine noSmallClique six G S hs red ?_ (by decide) impossibleSix
  intro x _ y _ z _ a b c
  have ne : ∀ u v, G.red u v → u ≠ v := by
    rintro u _ q rfl
    simp [G.loopless] at q
  apply G.noRed {x.2,y.2,z.2} (by simp [ne _ _ a,ne _ _ b,ne _ _ c])
  simp [a,b,c,(G.symm _ _).trans a,(G.symm _ _).trans b,(G.symm _ _).trans c]

theorem r_8_k_add_3_six_copy_octa_deletion (k n : ℕ) (hk : 4 ≤ k) (G : CliqueGraph n 4 k)
    (H : Finset (V 6 n)) (hH : OctaHittingSet G H) :
    Nonempty (CliqueGraph (6 * n - H.card) 8 (k + 3)) := by
  apply deleteCopies six G (sixBlue hk) H
  intro S hs red
  obtain ⟨v,⟨obs,p,rfl,_⟩,_⟩ := (red_k8_unique_octa_rotation G S hs red).2
  obtain ⟨i,hi⟩ := hH v obs p.1 p.2
  exact ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩

theorem r_8_k_add_3_six_copy_octa_free (k n : ℕ) (hk : 4 ≤ k) (G : CliqueGraph n 4 k)
    (hfree : OctaFree G) : Nonempty (CliqueGraph (6 * n) 8 (k + 3)) :=
  r_8_k_add_3_six_copy_octa_deletion k n hk G ∅ fun v h => (hfree ⟨v,h⟩).elim

def circulantRed (ds : List ℕ) (x y : Fin n) : Bool :=
  ds.contains ((y.val + n - x.val) % n)

def diffs251 : List ℕ :=
  [1,2,4,9,10,13,18,25,26,33,36,37,43,45,50,52,
   65,66,71,72,74,79,86,90,93,100,103,104,107,109,119,121,
   130,132,142,144,147,148,151,158,161,165,172,177,179,180,185,186,
   199,201,206,208,214,215,218,225,226,233,238,241,242,247,249,250]

def diffs252 : List ℕ :=
  [5,9,11,13,17,22,24,25,30,34,42,44,50,52,53,54,
   56,60,69,70,77,85,88,91,100,103,105,106,111,114,117,135,
   138,141,146,147,149,152,161,164,167,175,182,183,192,196,198,199,
   200,202,208,210,218,222,227,228,230,235,239,241,243,247]

def red251 : Fin 251 → Fin 251 → Bool := circulantRed diffs251
def red252 : Fin 252 → Fin 252 → Bool := circulantRed diffs252

section
variable {ds : List ℕ}

private theorem forward {x y : Fin n} (h : x < y) :
    circulantRed ds x y = ds.contains (y.val - x.val) := by
  unfold circulantRed
  rw [show y.val + n - x.val = y.val - x.val + n by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem backward {x y : Fin n} (h : x < y) :
    circulantRed ds y x = ds.contains (n - (y.val - x.val)) := by
  unfold circulantRed
  rw [Nat.mod_eq_of_lt (by omega),show x.val + n - y.val = n - (y.val - x.val) by omega]

private theorem symmetric (ds : List ℕ)
    (h : ∀ i : Fin n, ds.contains i.val = ds.contains (n - i.val)) (x y : Fin n) :
    circulantRed ds x y = circulantRed ds y x := by
  have step (u v : Fin n) (lt : u < v) : circulantRed ds u v = circulantRed ds v u := by
    rw [forward lt,backward lt]
    exact h ⟨v.val - u.val,by omega⟩
  rcases lt_trichotomy x y with lt|rfl|lt
  · exact step x y lt
  · rfl
  · exact (step y x lt).symm

private theorem loopless (ds : List ℕ) (h : ds.contains 0 = false) (x : Fin n) :
    circulantRed ds x x = false := by
  simpa [circulantRed,show x.val + n - x.val = n by omega] using h

private def mask (ds : List ℕ) : ℕ := ds.foldr (fun i acc => 2^i ||| acc) 0

private theorem lookup (ds : List ℕ) (i : ℕ) : (mask ds).testBit i = ds.contains i := by
  induction ds with
  | nil => simp [mask]
  | cons a t ih =>
    change (2^a ||| mask t).testBit i = _
    rw [Nat.testBit_or,Nat.testBit_two_pow,ih,List.contains_cons]
    have eq : decide (a = i) = (i == a) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,beq_iff_eq,eq_comm]
    rw [eq]

/-- Visit the largest remaining bit and remove it. Exhaustion requires the empty set. -/
private def allBits (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => s == 0
  | f+1, s => s == 0 ||
    (p s.log2 && allBits p f (s ^^^ 2^s.log2))

private def above (s x : ℕ) := s ^^^ (s % 2^(x+1))

private def noFour (d : ℕ) :=
  allBits (fun i =>
    let t := d &&& (d <<< i)
    allBits (fun j => (t &&& (d <<< j)) == 0) 64 t) 64 d

/-- Write the shifted labels as 0 < a < i < j < k < l < b.
The middle four are neighbours of zero. Intersect the earlier neighbours of
j,k,l for a, and the later neighbours of i,j,k for b, then test the edge ab. -/
private def noHept (n d : ℕ) :=
  allBits (fun i =>
    let t := d &&& (d <<< i)
    allBits (fun k =>
      allBits (fun l =>
        allBits (fun j =>
          let left := ((d >>> (n-j)) &&& (d >>> (n-k)) &&& (d >>> (n-l))) % 2^i
          let right := above (((d <<< i) &&& (d <<< j) &&& (d <<< k)) % 2^n) l
          allBits (fun a => (right &&& (d <<< a)) == 0) 64 left)
          64 (above ((d &&& (d >>> (n-l))) % 2^k) i))
        64 (above t k)) 64 t) 64 d

private theorem atBit {p : ℕ → Bool} {f s x : ℕ} (ok : allBits p f s) (hx : s.testBit x) :
    p x := by
  induction f generalizing s with
  | zero =>
    rw [allBits,beq_iff_eq] at ok
    simp [ok] at hx
  | succ f ih =>
    rw [allBits,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at ok
    rcases ok with rfl|⟨a,b⟩
    · simp at hx
    by_cases h : s.log2 = x
    · exact h ▸ a
    exact ih b (by simp [Nat.testBit_xor,h,hx])

private theorem aboveBit {s x y : ℕ} (lt : x < y) (h : s.testBit y) :
    (above s x).testBit y := by
  simp [above,Nat.testBit_xor,Nat.testBit_mod_two_pow,show x + 1 ≤ y from lt,h]

private theorem belowBit {s x y : ℕ} (lt : y < x) (h : s.testBit y) :
    (s % 2^x).testBit y := by
  simp [Nat.testBit_mod_two_pow,lt,h]

private theorem both {a b x : ℕ} (ha : a.testBit x) (hb : b.testBit x) :
    (a &&& b).testBit x := by simp [Nat.testBit_and,ha,hb]

private theorem emptyBits {a x : ℕ} (h : a == 0) (hx : a.testBit x) : False := by
  simp [beq_iff_eq.mp h] at hx

variable [NeZero m] {v : Fin m → Fin n}

/-- Subtracting the smallest label preserves the order and all directed gaps. -/
private def offset (v : Fin m → Fin n) (i : Fin m) := (v i).val - (v 0).val

private theorem offsetMono (hv : StrictMono v) : StrictMono (offset v) := by
  intro i j lt
  have base := hv.monotone (Fin.zero_le i)
  have step := hv lt
  unfold offset
  omega

private theorem originBit {i : Fin m} (hv : StrictMono v) (lt : 0 < i)
    (e : circulantRed ds (v 0) (v i)) : (mask ds).testBit (offset v i) := by
  rw [lookup]
  exact (forward (hv lt)).symm.trans e

private theorem laterBit {i j : Fin m} (hv : StrictMono v) (lt : i < j)
    (e : circulantRed ds (v i) (v j)) : (mask ds <<< offset v i).testBit (offset v j) := by
  have h := hv.monotone (Fin.zero_le i)
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,lookup]
  refine ⟨(offsetMono hv lt).le,?_⟩
  rw [show offset v j - offset v i = (v j).val - (v i).val by unfold offset; omega]
  exact (forward (hv lt)).symm.trans e

private theorem earlierBit {i j : Fin m} (hv : StrictMono v) (lt : i < j)
    (e : circulantRed ds (v j) (v i)) :
    (mask ds >>> (n - offset v j)).testBit (offset v i) := by
  have h := hv.monotone (Fin.zero_le i)
  have g := hv lt
  rw [Nat.testBit_shiftRight,lookup,show n - offset v j + offset v i =
    n - ((v j).val - (v i).val) by unfold offset; omega]
  exact (backward g).symm.trans e

private theorem fourFree (ok : noFour (mask ds)) (S : Finset (Fin n)) (hs : S.card = 4) :
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → circulantRed ds x y = true) := by
  intro red
  let v := S.orderEmbOfFin hs
  have e (i j : Fin 4) (lt : i < j) : circulantRed ds (v i) (v j) :=
    red _ (S.orderEmbOfFin_mem hs i) _ (S.orderEmbOfFin_mem hs j) (v.strictMono lt).ne
  have a (i) (lt : 0 < i) := originBit v.strictMono lt (e 0 i lt)
  have b (i j) (lt : i < j) := laterBit v.strictMono lt (e i j lt)
  have t := atBit ok (a 1 (by decide))
  have u := atBit t (both (a 2 (by decide)) (b 1 2 (by decide)))
  exact emptyBits u (both (both (a 3 (by decide)) (b 1 3 (by decide))) (b 2 3 (by decide)))

private theorem heptFree (ok : noHept n (mask ds)) :
    ¬ ∃ v : Fin 7 → Fin n, AntiHeptagonEdges (circulantRed ds) v := by
  rintro ⟨v,hv,red⟩
  have lt (i j : Fin 7) (h : i < j) := offsetMono hv h
  have fromZero (i : Fin 7) (h : 0 < i ∧ 0 + 1 ≠ i ∧ i + 1 ≠ 0) :=
    originBit hv h.1 (red 0 i h.1.ne h.2.1 h.2.2)
  have up (i j : Fin 7) (h : i < j ∧ i + 1 ≠ j ∧ j + 1 ≠ i) :=
    laterBit hv h.1 (red i j h.1.ne h.2.1 h.2.2)
  have down (i j : Fin 7) (h : i < j ∧ i + 1 ≠ j ∧ j + 1 ≠ i) :=
    earlierBit hv h.1 (red j i h.1.ne.symm h.2.2 h.2.1)
  have i := atBit ok (fromZero 2 (by decide))
  have k := atBit i (both (fromZero 4 (by decide)) (up 2 4 (by decide)))
  have l := atBit k (aboveBit (lt 4 5 (by decide))
    (both (fromZero 5 (by decide)) (up 2 5 (by decide))))
  have j := atBit l (aboveBit (lt 2 3 (by decide)) (belowBit (lt 3 4 (by decide))
    (both (fromZero 3 (by decide)) (down 3 5 (by decide)))))
  have a := atBit j (belowBit (lt 1 2 (by decide))
    (both (both (down 1 3 (by decide)) (down 1 4 (by decide))) (down 1 5 (by decide))))
  have bound : offset v 6 < n := by unfold offset; omega
  exact emptyBits a (both (aboveBit (lt 5 6 (by decide)) (belowBit bound
    (both (both (up 2 6 (by decide)) (up 3 6 (by decide))) (up 4 6 (by decide)))))
    (up 1 6 (by decide)))

end

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem g251_k4_free (S : Finset (Fin 251)) (hs : S.card = 4) :
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → red251 x y = true) :=
  fourFree (ds := diffs251) (by decide +kernel) S hs

theorem g251_anti_heptagon_free : ¬ ∃ v, AntiHeptagonEdges red251 v :=
  heptFree (n := 251) (ds := diffs251) (by decide +kernel)

theorem r_7_23_ge_1256_of_noBlue
    (hBlue : ∀ T : Finset (Fin 251), T.card = 20 →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red251 x y = false)) :
    Nonempty (CliqueGraph 1255 7 23) :=
  r_7_k_add_3_five_copy_anti_heptagon_free 20 251
    { red := red251
      loopless := loopless diffs251 (by decide +kernel)
      symm := symmetric diffs251 (by decide +kernel)
      noRed := g251_k4_free
      noBlue := hBlue } g251_anti_heptagon_free

theorem g252_k4_free (S : Finset (Fin 252)) (hs : S.card = 4) :
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → red252 x y = true) :=
  fourFree (ds := diffs252) (by decide +kernel) S hs

theorem g252_anti_heptagon_free : ¬ ∃ v, AntiHeptagonEdges red252 v :=
  heptFree (n := 252) (ds := diffs252) (by decide +kernel)

theorem r_7_22_ge_1261_of_noBlue
    (hBlue : ∀ T : Finset (Fin 252), T.card = 19 →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red252 x y = false)) :
    Nonempty (CliqueGraph 1260 7 22) :=
  r_7_k_add_3_five_copy_anti_heptagon_free 19 252
    { red := red252
      loopless := loopless diffs252 (by decide +kernel)
      symm := symmetric diffs252 (by decide +kernel)
      noRed := g252_k4_free
      noBlue := hBlue } g252_anti_heptagon_free
