import C4FRS7CompleteResolution

/-!
# Defect cycles at order 135

Averaging over the components of the missed-pair graph selects precisely
the principal mode and the modes of eigenvalue ±3. The trace on this
subspace vanishes by cancellation on its complement. The positive
nonprincipal modes then measure the excess of the cycle count over five.
-/

open Finset Matrix OddFRS OddFRS.Graph
noncomputable section

open private FRS7Complete.symmetric FRS7Complete.principal FRS7Complete.mode FRS7Complete.cancel
  FRS7Complete.zeroSum FRS7Complete.constantMode FRS7Complete.uniqueSquare
  from C4FRS7CompleteResolution

namespace Q11

local notation "V" => Fin 135
local notation "Mat" => Matrix V V ℝ
variable (G : C4BookGraph 135 111)

/-- The regular graph with its missed pairs. -/
def frame : Graph 135 11 := ofBook (q := 11) (by decide) ⟨5, rfl⟩ G

/-- Reachability by a finite sequence of defect edges. -/
def SameCycle : V → V → Prop :=
  Relation.ReflTransGen fun i j => j ∈ (frame G).D i

open scoped Classical in
def cycle (i : V) : Finset V := univ.filter (SameCycle G i)

def cycles : Finset (Finset V) := univ.image (cycle G)

private lemma reachable {i j : V} : j ∈ cycle G i ↔ SameCycle G i j := by
  simp [cycle]

private lemma self_mem (i : V) : i ∈ cycle G i :=
  (reachable G).2 .refl

private lemma cycle_mem (i : V) : cycle G i ∈ cycles G :=
  mem_image_of_mem _ (mem_univ i)

private lemma cycle_eq {i j : V} (h : SameCycle G i j) : cycle G j = cycle G i := by
  have rev : SameCycle G j i :=
    Relation.ReflTransGen.mono (fun _ _ => (frame G).symD.mp) j i
      (Relation.ReflTransGen.swap _ _ h)
  ext k
  rw [reachable, reachable]
  exact ⟨fun p => h.trans p, fun p => rev.trans p⟩

private lemma fiber {r : Finset V} (hr : r ∈ cycles G) (i : V) :
    i ∈ r ↔ cycle G i = r := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hr
  exact ⟨fun h => cycle_eq G ((reachable G).mp h), fun h => h ▸ self_mem G i⟩

private lemma inhabited {r : Finset V} (hr : r ∈ cycles G) : r.Nonempty := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hr
  exact ⟨j, self_mem G j⟩

private lemma partition_sum {R : Type} [AddCommMonoid R] (s : Finset V) (f : V → R) :
    ∑ i ∈ s, f i = ∑ r ∈ cycles G, ∑ i ∈ s ∩ r, f i := by
  rw [← sum_fiberwise_of_maps_to (s := s) (fun i _ => cycle_mem G i) f]
  refine sum_congr rfl fun r hr => ?_
  congr 1
  ext i
  rw [mem_filter, mem_inter, fiber G hr]

private lemma step {i j : V} (h : j ∈ (frame G).D i) : cycle G j = cycle G i :=
  cycle_eq G (.single h)

-- A maximum of a harmonic function propagates along every defect edge.
private lemma harmonic {v : V → ℝ} (hv : (frame G).E *ᵥ v = (2 : ℝ) • v)
    {i j : V} (h : cycle G i = cycle G j) : v i = v j := by
  obtain ⟨x, hx, top⟩ := exists_max_image (cycle G j) v ⟨j, self_mem G j⟩
  have ex := (fiber G (cycle_mem G j) x).mp hx
  have atMax (z : V) (hz : cycle G z = cycle G j) : v z = v x := by
    have path : SameCycle G x z := (reachable G).mp
      ((fiber G (cycle_mem G x) z).mpr (hz.trans ex.symm))
    clear hz
    induction path with
    | refl => rfl
    | @tail a b p e ih =>
      have sum : ∑ k ∈ (frame G).D a, v k = 2 * v a := by
        simpa only [E, entry, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul,
          ← sum_filter, filter_mem_eq_inter, univ_inter, Pi.smul_apply, smul_eq_mul]
          using congrFun hv a
      have le (k) (hk : k ∈ (frame G).D a) : v k ≤ v x :=
        top k ((fiber G (cycle_mem G j) k).mpr ((cycle_eq G (p.tail hk)).trans ex))
      apply (sum_eq_sum_iff_of_le le).mp _ b e
      rw [sum, ih, sum_const, (frame G).two_missing, nsmul_eq_mul]
      norm_num
  exact (atMax i h).trans (atMax j rfl).symm

/-- The matrix of componentwise averaging. -/
private def P : Mat := Matrix.of fun i j =>
  if cycle G i = cycle G j then ((cycle G j).card : ℝ)⁻¹ else 0

private lemma P_symm : (P G)ᵀ = P G := by
  ext i j
  by_cases h : cycle G i = cycle G j
  · simp [P, h]
  simp [P, h, Ne.symm h]

private lemma EP : (frame G).E * P G = (2 : ℝ) • P G := by
  ext i j
  unfold E
  rw [row_mul, sum_eq_card_nsmul (b := P G i j) (fun k hk => by simp only [P, of_apply, step G hk])]
  simp [(frame G).two_missing]

private lemma PE : P G * (frame G).E = (2 : ℝ) • P G := by
  have sym : (frame G).Eᵀ = (frame G).E := by
    ext i j
    simp only [transpose_apply, E, entry, of_apply]
    rw [if_congr (frame G).symD rfl rfl]
  simpa only [transpose_mul, transpose_smul, P_symm, sym] using
    congrArg Matrix.transpose (EP G)

private lemma pos (i : V) : (0 : ℝ) < (cycle G i).card :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i, self_mem G i⟩)

private lemma fixes {v : V → ℝ} (hv : (frame G).E *ᵥ v = (2 : ℝ) • v) :
    P G *ᵥ v = v := by
  funext i
  rw [mulVec, dotProduct]
  simp only [P, of_apply, ite_mul, zero_mul, ← sum_filter]
  have eq : (univ.filter fun j => cycle G i = cycle G j) = cycle G i := by
    ext j
    simp [fiber G (cycle_mem G i), eq_comm]
  rw [sum_eq_card_nsmul (b := ((cycle G i).card : ℝ)⁻¹ * v i) (fun j hj => by
    have h := (mem_filter.mp hj).2
    rw [← h, harmonic G hv h]), eq, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pos G i).ne',
    one_mul]

private lemma trP : (P G).trace = ((cycles G).card : ℝ) := by
  simp only [Matrix.trace, diag_apply, P, of_apply, if_true]
  rw [partition_sum G]
  refine Eq.trans (b := ∑ _ ∈ cycles G, (1 : ℝ)) ?_ (by rw [sum_const, nsmul_eq_mul, mul_one])
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp hr
  rw [univ_inter, sum_eq_card_nsmul (b := ((cycle G i).card : ℝ)⁻¹) (fun j hj => by
    rw [(fiber G hr j).mp hj]), nsmul_eq_mul, mul_inv_cancel₀ (pos G i).ne']

private lemma AP_entry (i j : V) :
    ((frame G).A * P G) i j =
      ((G.red i ∩ cycle G j).card : ℝ) * ((cycle G j).card : ℝ)⁻¹ := by
  change (entry G.red * P G) i j = _
  rw [row_mul]
  simp only [P, of_apply, ← fiber G (cycle_mem G j), ← sum_filter, filter_mem_eq_inter,
    sum_const, nsmul_eq_mul]

/-- Multiplicity in the real spectrum of the red adjacency matrix. -/
def multiplicity (x : ℝ) : ℕ :=
  #{i | (FRS7Complete.symmetric (frame G)).eigenvalues i = x}

private def T : Mat := (9 : ℝ) • ((frame G).A * P G + (3 : ℝ) • P G) - J

private def residual (x : ℝ) : ℝ := if x = 12 ∨ x^2 = 9 then 0 else x

-- On the constants J acts by 135. On the other modes the defect
-- eigenvalue is 11 - x², so only x = ±3 survives averaging.
private lemma actions {x : ℝ} {v : V → ℝ} (ev : (frame G).A *ᵥ v = x • v) :
    ((frame G).A - (frame G).A * P G) *ᵥ v = residual x • v ∧
    T G *ᵥ v = (if x = 3 then (54 : ℝ) else 0) • v := by
  let F := frame G
  have top : (↑(11 : ℕ) + 1 : ℝ) = 12 := by norm_num
  have e : F.E *ᵥ v = ((11 : ℝ) - x^2) • v + J *ᵥ v := by
    have a : (F.A * F.A) *ᵥ v = x^2 • v := by
      rw [← mulVec_mulVec, ev, mulVec_smul, ev, smul_smul, pow_two]
    rw [F.squareA, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec] at a
    rw [sub_smul, ← a]
    norm_num
    abel
  unfold T residual
  rw [sub_mulVec, sub_mulVec, smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, ev]
  by_cases hx : x = 12
  · subst x
    have j := FRS7Complete.constantMode F (v := v) (by rw [top]; exact ev)
    rw [j] at e ⊢
    norm_num at e
    have fixed := fixes G (v := v) (by rw [e]; module)
    rw [fixed, ev]
    norm_num
    module
  have j := FRS7Complete.zeroSum F ev (by rwa [top])
  rw [j, add_zero] at e
  rw [j]
  by_cases hs : x^2 = 9
  · rw [hs] at e
    norm_num at e
    rw [fixes G e, ev]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x^2 = (3 : ℝ)^2 by norm_num [hs]) with h|h <;>
      rw [h] <;> norm_num
    all_goals module
  have vanish : P G *ᵥ v = 0 := by
    have eq : ((11 : ℝ) - x^2) • (P G *ᵥ v) = (2 : ℝ) • (P G *ᵥ v) := by
      rw [← mulVec_smul, ← e, mulVec_mulVec, PE, smul_mulVec]
    exact (smul_eq_zero.mp (show ((11 : ℝ) - x^2 - 2) • (P G *ᵥ v) = 0 by
      rw [sub_smul, eq, sub_self])).resolve_left (by intro h; apply hs; linarith)
  have ne : x ≠ 3 := fun h => hs (by rw [h]; norm_num)
  simp [vanish, hx, hs, ne]

private lemma diagonalize (h : (frame G).A.IsHermitian) (X : Mat) (d : V → ℝ)
    (ev : ∀ i, X *ᵥ (h.eigenvectorBasis i).ofLp = d i • (h.eigenvectorBasis i).ofLp) :
    X.trace = ∑ i, d i ∧
      ((∀ k, 0 ≤ d k) → ∀ i, 0 ≤ X i i ∧ (X i i = 0 → ∀ j, X j i = 0)) := by
  let U : Mat := h.eigenvectorUnitary
  have u : star U * U = 1 := h.eigenvectorUnitary.property.1
  have v : U * star U = 1 := h.eigenvectorUnitary.property.2
  have eq : X * U = U * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (X *ᵥ (h.eigenvectorBasis j).ofLp) i = (h.eigenvectorBasis j).ofLp i * d j
    rw [ev, Pi.smul_apply, smul_eq_mul, mul_comm]
  constructor
  · rw [← Matrix.trace_diagonal, ← one_mul (diagonal d), ← u, mul_assoc, ← eq,
      trace_mul_comm, mul_assoc, v, mul_one]
  intro hd i
  have expand (j) : X j i = ∑ k, U j k * d k * U i k := by
    have decomp : X = U * diagonal d * star U := by rw [← eq, mul_assoc, v, mul_one]
    rw [decomp, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  have nn (k) (_ : k ∈ univ) : 0 ≤ U i k * d k * U i k := by
    rw [mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) (hd k)
  rw [expand]
  refine ⟨sum_nonneg nn, fun zero j => ?_⟩
  rw [expand]
  refine sum_eq_zero fun k hk => ?_
  have z := (sum_eq_zero_iff_of_nonneg nn).mp zero k hk
  simp only [mul_eq_zero] at z ⊢
  tauto

private lemma trAP : ((frame G).A * P G).trace = 0 := by
  let F := frame G
  let h := FRS7Complete.symmetric F
  obtain ⟨p, hp, rest⟩ := FRS7Complete.principal F h
  have top : (↑(11 : ℕ) + 1 : ℝ) = 12 := by norm_num
  have z : ∑ i ∈ univ.erase p, (if h.eigenvalues i ^ 2 = 9 then 0 else h.eigenvalues i) = 0 := by
    apply FRS7Complete.cancel _ h.eigenvalues (fun x => if x^2 = 9 then 0 else x)
    · intro i _
      by_cases a : h.eigenvalues i ^ 2 = 9 <;> simp [a]
    intro i hi
    obtain ⟨l, u, options⟩ := FRS7Complete.mode F h p hp i (rest i (mem_erase.mp hi).1)
    rcases options with pair|⟨s, hs⟩
    · exact Or.inl pair
    right
    rw [hs] at l u
    have band : 11 ≤ s^2+2 ∧ s^2 ≤ 11+2 := by exact_mod_cast And.intro l u
    have eq := FRS7Complete.uniqueSquare F.hq band.1 band.2 (t := 3) (by decide) (by decide)
    norm_num [hs, eq]
  have tr := (diagonalize G h (F.A - F.A * P G) (fun i => residual (h.eigenvalues i))
    (fun i => (actions G (h.mulVec_eigenvectorBasis i)).1)).1
  rw [trace_sub, F.traceA, ← sum_erase_add _ _ (mem_univ p)] at tr
  have same (i) (hi : i ∈ univ.erase p) :
      residual (h.eigenvalues i) = if h.eigenvalues i ^ 2 = 9 then 0 else h.eigenvalues i := by
    simp only [residual, ← top, rest i (mem_erase.mp hi).1, false_or]
  rw [sum_congr rfl same, z, hp, top] at tr
  simpa [residual, F] using tr

-- T is 54 times the projection onto the +3 eigenspace.
private lemma positive_modes :
    (cycles G).card = 5 + 2 * multiplicity G 3 ∧
    ∀ i, 0 ≤ T G i i ∧ (T G i i = 0 → ∀ j, T G j i = 0) := by
  let h := FRS7Complete.symmetric (frame G)
  obtain ⟨tr, nn⟩ := diagonalize G h (T G)
    (fun i => if h.eigenvalues i = 3 then 54 else 0)
    (fun i => (actions G (h.mulVec_eigenvectorBasis i)).2)
  refine ⟨?_, nn (fun i => by split <;> norm_num)⟩
  unfold T at tr
  rw [trace_sub, trace_smul, trace_add, trAP, trace_smul, trP, traceJ,
    ← sum_filter, sum_const, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at tr
  have eq : ((cycles G).card : ℝ) = 5 + 2 * multiplicity G 3 := by
    change 9 * (0 + 3 * ((cycles G).card : ℝ)) - 135 = (multiplicity G 3 : ℝ) * 54 at tr
    linarith
  exact_mod_cast eq

private lemma no_internal (i : V) : (G.red i ∩ cycle G i).card = 0 := by
  have tr : ∑ j, ((frame G).A * P G) j j = 0 := trAP G
  have nn (j : V) (_ : j ∈ univ) : 0 ≤ ((frame G).A * P G) j j := by
    rw [AP_entry]
    positivity
  have zero := (sum_eq_zero_iff_of_nonneg nn).mp tr i (mem_univ i)
  rw [AP_entry] at zero
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (inv_ne_zero (pos G i).ne'))

-- The commutation relation preserves the space of componentwise constants.
private lemma commute : (frame G).E * (frame G).A = (frame G).A * (frame G).E := by
  let F := frame G
  have e : F.E = (↑(11 : ℕ) : ℝ) • (1 : Mat) + J - F.A * F.A := by
    rw [F.squareA]
    abel
  change F.E * F.A = F.A * F.E
  rw [e, sub_mul, add_mul, mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    mul_one, F.AJ.1, F.AJ.2, mul_assoc]

private lemma equal_counts (i k j : V) (hik : cycle G i = cycle G k) :
    (G.red i ∩ cycle G j).card = (G.red k ∩ cycle G j).card := by
  let X := (frame G).A * P G
  have e : (frame G).E * X = (2 : ℝ) • X := by
    unfold X
    rw [← mul_assoc, commute, mul_assoc, EP, Matrix.mul_smul]
  have z := harmonic G (v := fun a => X a j) (funext fun a =>
    congrArg (fun Y : Mat => Y a j) e) hik
  change ((frame G).A * P G) i j = ((frame G).A * P G) k j at z
  rw [AP_entry, AP_entry] at z
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (inv_ne_zero (pos G j).ne') z)

/-- The red degree from a vertex of r into s, for defect cycles r and s. -/
def M (r s : Finset V) : ℕ :=
  if h : r.Nonempty then (G.red h.choose ∩ s).card else 0

private lemma uniform {r s : Finset V} (hr : r ∈ cycles G) (hs : s ∈ cycles G)
    {i : V} (hi : i ∈ r) : (G.red i ∩ s).card = M G r s := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hs
  have ne := inhabited G hr
  rw [M, dif_pos ne]
  exact equal_counts G i ne.choose j
    (((fiber G hr i).mp hi).trans ((fiber G hr _).mp ne.choose_spec).symm)

private lemma diagonal_empty {r : Finset V} (hr : r ∈ cycles G) : M G r r = 0 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hr
  rw [← uniform G hr hr (self_mem G i), no_internal]

private lemma row_sum {r : Finset V} (hr : r ∈ cycles G) :
    ∑ s ∈ cycles G, M G r s = 12 := by
  obtain ⟨i, hi⟩ := inhabited G hr
  have eq := partition_sum G (G.red i) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  rw [sum_congr rfl (fun s hs => (uniform G hr hs hi).symm), ← eq]
  exact (frame G).degree i

private lemma balance {r s : Finset V} (hr : r ∈ cycles G) (hs : s ∈ cycles G) :
    r.card * M G r s = s.card * M G s r := by
  have h := G.exchange s r
  rwa [sum_const_nat (fun _ hi => uniform G hr hs hi),
    sum_const_nat (fun _ hi => uniform G hs hr hi)] at h

private lemma two_steps {r s : Finset V} (hr : r ∈ cycles G) (hs : s ∈ cycles G) :
    ∑ k ∈ cycles G, M G r k * M G k s = 9 * (if r = s then 1 else 0) + s.card := by
  obtain ⟨i, hi⟩ := inhabited G hr
  have h := (frame G).second i s
  change (∑ j ∈ G.red i, (G.red j ∩ s).card) + _ + _ = _ at h
  have part (k) (hk : k ∈ cycles G) :
      ∑ j ∈ G.red i ∩ k, (G.red j ∩ s).card = M G r k * M G k s := by
    rw [sum_const_nat (fun _ hj => uniform G hk hs (mem_inter.mp hj).2), uniform G hr hk hi]
  have d : ((frame G).D i ∩ s).card = if r = s then 2 else 0 := by
    have mem (j) (hj : j ∈ (frame G).D i) : j ∈ s ↔ r = s := by
      rw [fiber G hs, step G hj, (fiber G hr i).mp hi]
    split
    · rename_i e
      rw [inter_eq_left.mpr (fun j hj => (mem j hj).mpr e), (frame G).two_missing]
    rename_i e
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj =>
      e ((mem j (mem_inter.mp hj).1).mp (mem_inter.mp hj).2))
  rw [partition_sum G, sum_congr rfl part, d, (frame G).degree] at h
  simp only [fiber G hs, (fiber G hr i).mp hi] at h
  split_ifs at * <;> omega

end Q11

open Q11

/-- No red edge has both ends in a single component of the defect graph. -/
theorem q11_defect_cycles_independent (G : C4BookGraph 135 111) {i j : Fin 135}
    (h : SameCycle G i j) : j ∉ G.red i := by
  intro hij
  exact (card_pos.mpr (show (G.red i ∩ cycle G i).Nonempty from
    ⟨j, mem_inter.mpr ⟨hij, (reachable G).mpr h⟩⟩)).ne' (no_internal G i)

/-- The core is empty and every red edge extends to exactly one triangle. -/
theorem q11_every_red_edge_unique_triangle (G : C4BookGraph 135 111) :
    (frame G).core = ∅ ∧
    ∀ i j, j ∈ G.red i → (G.red i ∩ G.red j).card = 1 := by
  have disjoint (i j) (hd : j ∈ (frame G).D i) : j ∉ G.red i :=
    q11_defect_cycles_independent G (.single hd)
  constructor
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have empty : (frame G).M i = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      disjoint i j (mem_inter.mp hj).2 (mem_inter.mp hj).1
    have h := (frame G).core_iff.mp hi
    rw [empty, card_empty] at h
    contradiction
  intro i j hij
  have ne := (frame G).red_ne (x := i) (z := j) hij
  have nz : (G.red i ∩ G.red j).card ≠ 0 := by
    rw [inter_comm]
    exact fun h => disjoint i j ((frame G).memD.mpr ⟨ne, h⟩) hij
  have := G.c4 ne.symm
  omega

namespace Q11

local notation "V" => Fin 135
variable (G : C4BookGraph 135 111)

/-- Unordered triples spanning all three red edges. -/
def triangles : Finset (Finset V) :=
  univ.filter fun t => t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∈ G.red i

private lemma through_edge (i j : V) (h : j ∈ G.red i) :
    ((triangles G).filter (i ∈ ·) |>.filter (j ∈ ·)).card = 1 := by
  obtain ⟨k, hk⟩ := card_eq_one.mp ((q11_every_red_edge_unique_triangle G).2 i j h)
  obtain ⟨a, b⟩ := mem_inter.mp (show k ∈ G.red i ∩ G.red j by rw [hk]; exact mem_singleton_self _)
  have size : ({i, j, k} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨i, j, k, ((frame G).red_ne h).symm, ((frame G).red_ne a).symm,
      ((frame G).red_ne b).symm, rfl⟩
  refine card_eq_one.mpr ⟨{i, j, k}, ?_⟩
  ext t
  simp only [triangles, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨⟨ht, clique⟩, hi⟩, hj⟩
    refine eq_of_subset_of_card_le ?_ (size.trans ht.symm).le
    intro x hx
    by_cases xi : i = x
    · simp [xi]
    by_cases xj : j = x
    · simp [xj]
    have xk : x ∈ G.red i ∩ G.red j := mem_inter.mpr ⟨clique i hi x hx xi, clique j hj x hx xj⟩
    rw [hk, mem_singleton] at xk
    simp [xk]
  rintro rfl
  exact ⟨⟨⟨size, by simp [h, a, b, G.symm.mp h, G.symm.mp a, G.symm.mp b]⟩, by simp⟩, by simp⟩

private lemma incidences (s : Finset V) (B : Finset (Finset V)) :
    ∑ i ∈ s, (B.filter (i ∈ ·)).card = ∑ t ∈ B, (s ∩ t).card := by
  simp only [card_filter]
  rw [sum_comm]
  simp only [sum_boole, filter_mem_eq_inter, Nat.cast_id]

end Q11

/-- The triangles form a partial triple system of replication number six. -/
theorem q11_triangle_counts (G : C4BookGraph 135 111) :
    (∀ i, ((triangles G).filter (i ∈ ·)).card = 6) ∧ (triangles G).card = 270 := by
  have localCount (i) : ((triangles G).filter (i ∈ ·)).card = 6 := by
    have two (t) (ht : t ∈ (triangles G).filter (i ∈ ·)) : (G.red i ∩ t).card = 2 := by
      obtain ⟨ht, hi⟩ := mem_filter.mp ht
      obtain ⟨size, clique⟩ := (mem_filter.mp ht).2
      have eq : G.red i ∩ t = t.erase i := by
        ext j
        rw [mem_inter, mem_erase]
        exact ⟨fun h => ⟨(frame G).red_ne h.1, h.2⟩,
          fun h => ⟨clique i hi j h.2 h.1.symm, h.2⟩⟩
      rw [eq, card_erase_of_mem hi, size]
    have eq := incidences (G.red i) ((triangles G).filter (i ∈ ·))
    rw [sum_const_nat (through_edge G i), sum_const_nat two,
      show (G.red i).card = 12 from (frame G).degree i] at eq
    omega
  refine ⟨localCount, ?_⟩
  have eq := incidences univ (triangles G)
  simp only [univ_inter] at eq
  rw [sum_const_nat (fun i _ => localCount i),
    sum_const_nat (m := 3) (fun _ ht => (mem_filter.mp ht).2.1), card_univ, Fintype.card_fin] at eq
  omega

/-- The excess of the negative exceptional multiplicity is exactly four. -/
theorem q11_spectral_multiplicities (G : C4BookGraph 135 111) :
    Q11.multiplicity G (-3) = Q11.multiplicity G 3 + 4 ∧
    (cycles G).card = 5 + 2 * Q11.multiplicity G 3 := by
  refine ⟨?_, (positive_modes G).1⟩
  let F := frame G
  let h := FRS7Complete.symmetric F
  obtain ⟨p, hp, rest⟩ := FRS7Complete.principal F h
  have tr := (diagonalize G h (F.A - F.A * P G) (fun i => residual (h.eigenvalues i))
    (fun i => (actions G (h.mulVec_eigenvectorBasis i)).1)).1
  rw [trace_sub, trAP, sub_zero, h.trace_eq_sum_eigenvalues, ← sub_eq_zero,
    ← sum_sub_distrib] at tr
  change ∑ i, (h.eigenvalues i - Q11.residual (h.eigenvalues i)) = 0 at tr
  have terms (i) (_ : i ∈ univ) :
      h.eigenvalues i - residual (h.eigenvalues i) =
        (if i = p then 12 else 0) + (if h.eigenvalues i = 3 then 3 else 0) -
        (if h.eigenvalues i = -3 then 3 else 0) := by
    by_cases ip : i = p
    · norm_num [ip, hp, Q11.residual]
    have ne := rest i ip
    norm_num at ne
    by_cases sq : h.eigenvalues i ^ 2 = 9
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (show h.eigenvalues i ^ 2 = (3 : ℝ)^2 by norm_num [sq]) with e|e <;>
        norm_num [ip, e, Q11.residual]
    have a : h.eigenvalues i ≠ 3 := fun e => sq (by rw [e]; norm_num)
    have b : h.eigenvalues i ≠ -3 := fun e => sq (by rw [e]; norm_num)
    simp [Q11.residual, ip, sq, ne, a, b]
  rw [sum_congr rfl terms, sum_sub_distrib, sum_add_distrib, sum_ite_eq',
    if_pos (mem_univ p), ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at tr
  change 12 + (Q11.multiplicity G 3 : ℝ) * 3 - (Q11.multiplicity G (-3) : ℝ) * 3 = 0 at tr
  exact_mod_cast (show (Q11.multiplicity G (-3) : ℝ) = Q11.multiplicity G 3 + 4 by linarith)

theorem q11_defect_cycle_count_odd_ge_five (G : C4BookGraph 135 111) :
    Odd (cycles G).card ∧ 5 ≤ (cycles G).card := by
  rw [(positive_modes G).1]
  exact ⟨⟨multiplicity G 3 + 2, by omega⟩, by omega⟩

/-- The quotient is equitable, is balanced by cycle lengths, and has
square equal to nine times the identity plus the row of cycle lengths. -/
theorem q11_defect_cycle_equitable_quotient (G : C4BookGraph 135 111) :
    ∀ r ∈ cycles G, Q11.M G r r = 0 ∧ (∑ s ∈ cycles G, Q11.M G r s) = 12 ∧
    ∀ s ∈ cycles G, (∀ i ∈ r, (G.red i ∩ s).card = Q11.M G r s) ∧
      r.card * Q11.M G r s = s.card * Q11.M G s r ∧
      ∑ k ∈ cycles G, Q11.M G r k * Q11.M G k s =
        9 * (if r = s then 1 else 0) + s.card :=
  fun _ hr => ⟨diagonal_empty G hr, row_sum G hr, fun _ hs =>
    ⟨fun _ hi => uniform G hr hs hi, balance G hr hs, two_steps G hr hs⟩⟩

/-- The diagonal of the positive spectral projection bounds every length.
Equality forces the whole corresponding column of the projection to vanish. -/
theorem q11_defect_cycle_lengths (G : C4BookGraph 135 111) :
    (∑ r ∈ cycles G, r.card) = 135 ∧
    ∀ r ∈ cycles G, 3 ≤ r.card ∧ r.card ≤ 27 ∧
      (r.card = 27 → ∀ s ∈ cycles G, s ≠ r → Q11.M G s r = 3) := by
  constructor
  · have eq := partition_sum G univ (fun _ => (1 : ℕ))
    simpa only [univ_inter, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] using eq.symm
  intro r hr
  obtain ⟨i, _, rfl⟩ := mem_image.mp hr
  have small : 3 ≤ (cycle G i).card := by
    have sub : insert i ((frame G).D i) ⊆ cycle G i := by
      intro j hj
      rcases mem_insert.mp hj with rfl|e
      · exact self_mem G _
      exact (reachable G).mpr (.single e)
    have le := card_le_card sub
    rw [card_insert_of_notMem (fun m => ((frame G).memD.mp m).1 rfl),
      (frame G).two_missing] at le
    exact le
  obtain ⟨nn, vanish⟩ := (positive_modes G).2 i
  have p := Q11.pos G i
  have diag : T G i i = 27 / ((cycle G i).card : ℝ) - 1 := by
    simp only [T, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      AP_entry, no_internal, Nat.cast_zero, zero_mul, zero_add]
    simp only [P, J, of_apply, if_true]
    ring
  refine ⟨small, ?_, ?_⟩
  · rw [diag, sub_nonneg, le_div_iff₀ p, one_mul] at nn
    exact_mod_cast nn
  intro full s hs ne
  obtain ⟨j, _, rfl⟩ := mem_image.mp hs
  have e := vanish (by rw [diag, full]; norm_num) j
  simp only [T, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    AP_entry, uniform G hs hr (self_mem G j), full] at e
  norm_num [P, J, ne] at e
  exact_mod_cast (show (Q11.M G (cycle G j) (cycle G i) : ℝ) = 3 by linarith)

/-- At the minimum count every component attains the length bound. -/
theorem q11_five_cycle_unique_parameters (G : C4BookGraph 135 111)
    (five : (cycles G).card = 5) :
    ∀ r ∈ cycles G, r.card = 27 ∧ ∀ s ∈ cycles G, r ≠ s → Q11.M G r s = 3 := by
  obtain ⟨total, bounds⟩ := q11_defect_cycle_lengths G
  have size := (sum_eq_sum_iff_of_le (fun r hr => (bounds r hr).2.1)).mp
    (by rw [total, sum_const, five]; rfl)
  exact fun r hr => ⟨size r hr, fun s hs ne => (bounds s hs).2.2 (size s hs) r hr ne⟩

end
