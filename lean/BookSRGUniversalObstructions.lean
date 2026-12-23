import AllGapBookRegular
import BookSRGAndVarianceBounds
import BookSRGFermatAndSmallEigenvalue

/-! # Spectral obstructions for regular critical book graphs -/

open UniversalCompass

/-- Write the trace identity for the negative eigenvalue as
`(d + 2r + 1) * (b - g) = c`, where `g` is its multiplicity.
Equality of the divisor with `c` would give `g + 1 = b`. -/
private theorem spectral_proper_divisor {n k l u r d b c : ℕ} (H : SRG (n+1) k l u)
    (roots : SRG.Roots k l u r (-(d+r+1 : ℝ))) (hc : 0 < c)
    (trace : k + n*r + c = (d+(2*r+1))*b)
    (order : d+(2*r+1) = c → b^2 ≤ n+2) :
    d+(2*r+1) ∣ c ∧ d+(2*r+1) < c := by
  let g := H.mult (-(d+r+1 : ℝ))
  have hg : (d+(2*r+1))*g = k+n*r := by
    have ht := H.multiplicity roots.swap
    push_cast at ht
    suffices ((d : ℝ)+(2*r+1))*g = k+(n : ℝ)*r by exact_mod_cast this
    unfold g
    linarith only [ht]
  rw [← hg] at trace
  have hv : d+(2*r+1) ∣ c := by
    rw [Nat.dvd_add_iff_right (Nat.dvd_mul_right _ g), trace]
    exact Nat.dvd_mul_right _ _
  refine ⟨hv, (Nat.le_of_dvd hc hv).lt_of_ne ?_⟩
  intro heq
  have hgb : g+1 = b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d+(2*r+1) by positivity)
    rw [mul_add, mul_one, ← trace, heq]
  have hN := order heq
  have hab : 2*(n+1) ≤ g*(g+3) := (srg_absolute_bound H roots).2
  rw [← hgb] at hN
  have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h] at hab; omega)
  nlinarith

/-! ## The upper regular degree -/

/-- The discriminant root is a proper divisor of the odd part of the shifted cubic. -/
theorem top_regular_proper_divisor (r d m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = r*(d+r+1)) :
    d + (2*r+1) ∣ (2*r+1)*(2*r^2+2*r+1) ∧ d + (2*r+1) < (2*r+1)*(2*r^2+2*r+1) := by
  have roots : SRG.Roots (2*m+d) (m-1) (m+d) r (-(d+r+1 : ℝ)) := by
    constructor
    · push_cast [Nat.cast_sub hm]
      ring
    · rw [h]
      push_cast
      ring
  apply spectral_proper_divisor (b := (2*r+1)^2) (top_regular_srg d m hm G reg) roots
    (by positivity) (by rw [h]; ring)
  intro heq
  have hd : d = 2*r*(r+1)*(2*r+1) := by linarith
  rw [h, hd]
  linarith

/-- At the largest candidate gap the order would be `(2r+1)^4`. -/
theorem top_regular_extreme_gap_impossible (r : ℕ) (hr : 1 ≤ r) :
    let d := 2*r*(r+1)*(2*r+1)
    let m := r*(d+r+1)
    ∀ G : BookGraph (4*m + 2*d + 1) m (m+d), (∀ v, G.deg v = 2*(m : ℤ) + d) → False := by
  intro d m G reg
  have hm : 1 ≤ m := Nat.mul_pos hr (by positivity)
  have h := (top_regular_proper_divisor r d m hm G reg rfl).2
  exact h.ne (by unfold d; ring)

/-- If both odd factors are prime, only the larger prime can be the discriminant root. -/
theorem top_regular_prime_pair_unique (r d m : ℕ) (_hr : 1 ≤ r) (hd : 2 ≤ d) (_he : Even d)
    (hm : 1 ≤ m) (hp : Nat.Prime (2*r+1)) (hq : Nat.Prime (2*r^2+2*r+1))
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = r*(d+r+1)) : d = 2*r^2 ∧ m = r*(2*r^2+r+1) := by
  obtain ⟨hdiv, hlt⟩ := top_regular_proper_divisor r d m hm G reg h
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hdiv
  have hd' : d = 2*r^2 := by
    rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> linarith
  exact ⟨hd', by rw [h, hd']⟩

theorem top_regular_r5_unique (d m : ℕ) (hd : 2 ≤ d) (he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = 5*(d+6)) : d = 50 ∧ m = 280 :=
  top_regular_prime_pair_unique 5 d m (by decide) hd he hm (by norm_num) (by norm_num) G reg h

theorem top_regular_r9_unique (d m : ℕ) (hd : 2 ≤ d) (he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = 9*(d+10)) : d = 162 ∧ m = 1548 :=
  top_regular_prime_pair_unique 9 d m (by decide) hd he hm (by norm_num) (by norm_num) G reg h

theorem top_regular_r14_unique (d m : ℕ) (hd : 2 ≤ d) (he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = 14*(d+15)) : d = 392 ∧ m = 5698 :=
  top_regular_prime_pair_unique 14 d m (by decide) hd he hm (by norm_num) (by norm_num) G reg h

theorem top_regular_r29_unique (d m : ℕ) (hd : 2 ≤ d) (he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = 29*(d+30)) : d = 1682 ∧ m = 49648 :=
  top_regular_prime_pair_unique 29 d m (by decide) hd he hm (by norm_num) (by norm_num) G reg h

theorem top_regular_r3_classification (d m : ℕ) (hd : 2 ≤ d) (_he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = 3*(d+4)) : (d = 18 ∧ m = 66) ∨ (d = 28 ∧ m = 96) := by
  obtain ⟨hv, hl⟩ := top_regular_proper_divisor 3 d m hm G reg h
  have candidates : ∀ i : Fin 175, i.val ∣ 175 → 7 < i.val → i.val = 25 ∨ i.val = 35 := by
    decide +kernel
  have : d+7 = 25 ∨ d+7 = 35 := candidates ⟨d+7, hl⟩ hv (by change 7 < d+7; omega)
  omega

theorem top_regular_r4_classification (d m : ℕ) (hd : 2 ≤ d) (_he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m+d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (h : m = 4*(d+5)) : (d = 32 ∧ m = 148) ∨ (d = 114 ∧ m = 476) := by
  obtain ⟨hv, hl⟩ := top_regular_proper_divisor 4 d m hm G reg h
  have candidates : ∀ i : Fin 369, i.val ∣ 369 → 9 < i.val → i.val = 41 ∨ i.val = 123 := by
    decide +kernel
  have : d+9 = 41 ∨ d+9 = 123 := candidates ⟨d+9, hl⟩ hv (by change 9 < d+9; omega)
  omega

/-! ## The lower regular degree -/

private theorem bot_roots {r t m : ℕ} (hm : 1 ≤ m) (h : m+t = r*(t+r+1)) :
    SRG.Roots (2*m+2*t) (m-1) (m+t) r (-(t+r+1 : ℝ)) := by
  constructor
  · push_cast [Nat.cast_sub hm]
    ring
  · have h' : (m : ℝ)+t = r*(t+r+1 : ℝ) := by exact_mod_cast h
    push_cast
    linarith

/-- The trace and absolute bound give a proper divisor of half the product
of three consecutive integers, with no parity restriction on the gap. -/
theorem bot_regular_proper_divisor (r t m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*t + 1) m (m+3*t)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*t)
    (h : m+t = r*(t+r+1)) :
    t+(2*r+1) ∣ 2*r*(r+1)*(2*r+1) ∧ t+(2*r+1) < 2*r*(r+1)*(2*r+1) := by
  apply spectral_proper_divisor (b := 4*r*(r+1)) (bot_regular_srg t m hm G reg)
    (bot_roots hm h) (by positivity)
  · linarith only [h, congrArg (fun x => x*r) h]
  · intro heq
    linarith only [h, congrArg (fun x => x*(4*r+2)) heq]

/-- Independently, the second Krein inequality bounds the discriminant root
by half the dividend in the multiplicity constraint. -/
theorem bot_regular_krein_bound (r t m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*t + 1) m (m+3*t)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*t)
    (h : m+t = r*(t+r+1)) : t+(2*r+1) ≤ r*(r+1)*(2*r+1) := by
  have hk := (srg_krein_conditions (bot_regular_srg t m hm G reg) (bot_roots hm h)).2
  push_cast at hk
  have h' : (m : ℝ)+t = r*(t+r+1 : ℝ) := by exact_mod_cast h
  rw [show 2*(m : ℝ)+2*t = 2*r*(t+r+1 : ℝ) by linarith only [h']] at hk
  suffices (t : ℝ)+(2*r+1) ≤ (r : ℝ)*(r+1)*(2*r+1) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t+r+1 by positivity)
  linarith only [hk]

theorem bot_regular_extreme_gap_impossible (r : ℕ) (hr : 1 ≤ r) :
    let t := (2*r+1)*(2*r^2+2*r-1)
    let m := r^2+r+t*(r-1)
    ∀ G : BookGraph (4*m + 6*t + 1) m (m+3*t), (∀ v, G.deg v = 2*(m : ℤ) + 2*t) → False := by
  intro t m G reg
  have hm : 1 ≤ m := by unfold m; omega
  have h : m+t = r*(t+r+1) := by
    unfold m
    rw [add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
    ring
  apply (bot_regular_proper_divisor r t m hr hm G reg h).2.ne
  unfold t
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*r^2+2*r)]
  ring

theorem bot_regular_r2_classification (t m : ℕ) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*t + 1) m (m+3*t)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*t)
    (h : m = t+6) : t ∈ ({5, 7, 10, 15, 25} : Finset ℕ) := by
  have hr : m+t = 2*(t+2+1) := by omega
  have hv : t+5 ∣ 60 := (bot_regular_proper_divisor 2 t m (by decide) hm G reg hr).1
  have hl : t+5 ≤ 30 := bot_regular_krein_bound 2 t m hm G reg hr
  have candidates : ∀ i : Fin 26, 2 ≤ i.val → i.val+5 ∣ 60 →
      i.val ∈ ({5, 7, 10, 15, 25} : Finset ℕ) := by decide +kernel
  exact candidates ⟨t, by omega⟩ ht hv

/-! ## Small book sizes at the lower regular degree -/

/-- The first three possible discriminant roots are `t+3`, `t+5`, and `t+7`. -/
theorem bot_regular_size_alternatives (t m : ℕ) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*t + 1) m (m+3*t)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*t) :
    m = 2 ∨ m = t+6 ∨ 2*t+12 ≤ m := by
  obtain ⟨a, ha, _⟩ := bot_regular_forces_srg_div t m ht hm G reg
  have hl : t+2 < a := by nlinarith
  have h4 : a ≠ t+4 := by intro e; rw [e] at ha; ring_nf at ha; omega
  have h6 : a ≠ t+6 := by intro e; rw [e] at ha; ring_nf at ha; omega
  rcases (show a = t+3 ∨ a = t+5 ∨ t+7 ≤ a by omega) with rfl | rfl | h
  · left; linarith
  · right; left; linarith
  · right; right; nlinarith

theorem bot_regular_m1_impossible (t : ℕ) (ht : 2 ≤ t)
    (G : BookGraph (4*1 + 6*t + 1) 1 (1+3*t)) (reg : ∀ v, G.deg v = 2 + 2*(t : ℤ)) :
    False := by
  have := bot_regular_size_alternatives t 1 ht le_rfl G reg
  omega

theorem bot_regular_t_le_m_sub_six (t m : ℕ) (ht : 2 ≤ t) (hm : 3 ≤ m)
    (G : BookGraph (4*m + 6*t + 1) m (m+3*t)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*t) :
    t+6 ≤ m := by
  have := bot_regular_size_alternatives t m ht (by omega) G reg
  omega

theorem bot_regular_m_le_12_forces (t m : ℕ) (ht : 2 ≤ t) (hm : 1 ≤ m) (hu : m ≤ 12)
    (G : BookGraph (4*m + 6*t + 1) m (m+3*t)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*t) :
    (t = 3 ∧ m = 2) ∨ (t = 5 ∧ m = 11) := by
  rcases bot_regular_size_alternatives t m ht hm G reg with rfl | h | h
  · revert reg G
    rw [show 4*2 + 6*t + 1 = 6*t+9 by omega, add_comm 2 (3*t)]
    intro G reg
    exact Or.inl ⟨bot_regular_m2_unique_d9 t ht G (fun v => by rw [reg]; ring), rfl⟩
  · have hs := bot_regular_r2_classification t m ht hm G reg h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · omega

theorem bot_regular_small_m_exclusion (t m : ℕ) (ht : 2 ≤ t)
    (hm : m ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 10, 12} : Finset ℕ))
    (G : BookGraph (4*m + 6*t + 1) m (m+3*t)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*t) :
    False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have := bot_regular_m_le_12_forces t m ht (by omega) (by omega) G reg
  omega
