import AllGapBookRegular
import BookSRGAndVarianceBounds

/-! # Power-of-two gaps and small positive eigenvalues of regular critical book graphs -/

open UniversalCompass

/-! ## The upper regular degree -/

theorem top_regular_pow2_div_and_bound (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*(2^k) + 1) m (m + 2^k))
    (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2^k) :
    ∃ a : ℕ, a^2 = 4*m + (2^k + 1)^2 ∧ a ∣ (2^k)^2 + 1 ∧
      4*m ≤ ((2^k)^2 + 1)^2 - (2^k + 1)^2 := by
  have hd : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨a, ho, ha, hv⟩ := top_regular_forces_srg_div (2^k) m hd
    (even_two.pow_of_ne_zero (by omega)) hm G (by simpa using reg)
  have h := (ho.coprime_two_right.pow_right k).dvd_of_dvd_mul_left hv
  refine ⟨a, ha, h, Nat.le_sub_of_add_le ?_⟩
  rw [← ha]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) h) 2

theorem top_regular_fermat_prime_unique (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hprime : Nat.Prime ((2^k)^2 + 1))
    (G : BookGraph (4*m + 2*(2^k) + 1) m (m + 2^k))
    (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2^k) :
    4*m = ((2^k)^2 + 1)^2 - (2^k + 1)^2 := by
  obtain ⟨a, ha, hv, _⟩ := top_regular_pow2_div_and_bound k m hk hm G reg
  rcases (Nat.dvd_prime hprime).mp hv with rfl | rfl
  · omega
  · exact Nat.eq_sub_of_add_eq ha.symm

theorem gap16_top_regular_forces_16440 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 33) m (m + 16)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 16) :
    m = 16440 := by
  have hp : Nat.Prime 257 := by norm_num
  have h := top_regular_fermat_prime_unique 4 m (by decide) hm hp G reg
  norm_num at h
  omega

theorem gap256_top_regular_forces_1073758080 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 513) m (m + 256)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 256) :
    m = 1073758080 := by
  have hp : Nat.Prime 65537 := by norm_num
  have h := top_regular_fermat_prime_unique 8 m (by decide) hm hp G reg
  norm_num at h
  omega

/-- Modulo the discriminant root `d + c`, the cubic `d*(d^2 + 1)`
is congruent to `-c*(c^2 + 1)`. -/
private theorem top_shift_dvd {d m : ℕ} (hd : 2 ≤ d) (he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m + d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (c : ℕ) (hs : 4*m + (d + 1)^2 = (d + c)^2) : d + c ∣ c*(c^2 + 1) := by
  obtain ⟨a, _, ha, hv⟩ := top_regular_forces_srg_div d m hd he hm G reg
  rw [(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ha.trans hs)] at hv
  rw [Nat.dvd_add_iff_right hv, Nat.dvd_add_iff_left (Nat.dvd_mul_right (d+c) (d*c))]
  exact ⟨d^2 + c^2 + 1, by ring⟩

theorem top_regular_r1_unique_d2_m4 (d m : ℕ) (hd : 2 ≤ d) (he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m + d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (hr : m = d + 2) : d = 2 ∧ m = 4 := by
  have hv : d + 3 ∣ 30 := top_shift_dvd hd he hm G reg 3 (by rw [hr]; ring)
  have candidates : ∀ i : Fin 31, 2 ≤ i.val → Even i.val → i.val + 3 ∣ 30 →
      i.val = 2 ∨ i.val = 12 := by decide
  have hl := Nat.le_of_dvd (by decide : 0 < 30) hv
  have h : d = 2 ∨ d = 12 := candidates ⟨d, by omega⟩ hd he hv
  rcases h with rfl | rfl
  · exact ⟨rfl, hr⟩
  · have := gap12_top_regular_forces_four m hm G reg
    omega

theorem top_regular_r2_unique_d8_m22 (d m : ℕ) (hd : 2 ≤ d) (he : Even d) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 2*d + 1) m (m + d)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + d)
    (hr : m = 2*d + 6) : d = 8 ∧ m = 22 := by
  have hv : d + 5 ∣ 130 := top_shift_dvd hd he hm G reg 5 (by rw [hr]; ring)
  have candidates : ∀ i : Fin 131, 2 ≤ i.val → Even i.val → i.val + 5 ∣ 130 →
      i.val = 8 ∨ i.val = 60 := by decide
  have hl := Nat.le_of_dvd (by decide : 0 < 130) hv
  have h : d = 8 ∨ d = 60 := candidates ⟨d, by omega⟩ hd he hv
  rcases h with rfl | rfl
  · exact ⟨rfl, hr⟩
  · subst m
    let H : SRG 625 312 125 186 := top_regular_srg 60 126 hm G reg
    have roots : SRG.Roots 312 125 186 2 (-63) := by constructor <;> norm_num
    have ht := H.multiplicity roots.swap
    have hg : H.mult (-63) = 24 := by
      exact_mod_cast (show (H.mult (-63) : ℝ) = 24 by norm_num at ht; linarith)
    have hb := (srg_absolute_bound H roots).2
    rw [hg] at hb
    omega

/-! ## The lower regular degree -/

theorem bot_regular_pow2_div (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 6*(2^k) + 1) m (m + 3*(2^k)))
    (reg : ∀ v, G.deg v = 2*(m : ℤ) + 2*2^k) :
    ∃ a : ℕ, a^2 = 4*m + (2^k)^2 + 6*(2^k) + 1 ∧ a ∣ (2^k)^2 - 1 := by
  have ht : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨a, ha, hv⟩ := bot_regular_forces_srg_div (2^k) m ht hm G (by simpa using reg)
  have hs : a^2 = 4*m + (2^k)^2 + 6*(2^k) + 1 := by rw [ha]; ring
  have ho : Odd a := by
    rw [← Nat.odd_pow_iff (by decide : 2 ≠ 0), hs]
    simp [parity_simps, show k ≠ 0 by omega]
  exact ⟨a, hs, (ho.coprime_two_right.pow_right k).dvd_of_dvd_mul_left hv⟩

theorem gap6_bot_regular_impossible (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 13) m (m + 6)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 4) :
    False := by
  obtain ⟨a, ha, hv⟩ := bot_regular_pow2_div 1 m le_rfl hm G reg
  have hl : a ≤ 3 := Nat.le_of_dvd (by decide) hv
  nlinarith

namespace BookSRGFermatAndSmallEigenvalue

theorem gap12_bot_regular_forces_46 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 25) m (m + 12)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 8) :
    m = 46 := by
  obtain ⟨a, ha, hv⟩ := bot_regular_pow2_div 2 m (by decide) hm G reg
  have hl : a ≤ 15 := Nat.le_of_dvd (by decide) hv
  interval_cases a <;> omega

end BookSRGFermatAndSmallEigenvalue

theorem gap24_bot_regular_forces_82_or_964 (m : ℕ) (hm : 1 ≤ m)
    (G : BookGraph (4*m + 49) m (m + 24)) (reg : ∀ v, G.deg v = 2*(m : ℤ) + 16) :
    m = 82 ∨ m = 964 := by
  obtain ⟨a, ha, hv⟩ := bot_regular_pow2_div 3 m (by decide) hm G reg
  have candidates : ∀ i : Fin 64, i.val ∣ 63 → 113 < i.val^2 →
      i.val = 21 ∨ i.val = 63 := by decide
  have hl : a ≤ 63 := Nat.le_of_dvd (by decide) hv
  have h : a = 21 ∨ a = 63 := candidates ⟨a, by omega⟩ hv (by change 113 < a^2; omega)
  rcases h with rfl | rfl <;> omega

/-- At book size two the roots are `1` and `-(t + 2)`. The second Krein
inequality reduces to `(t + 2) * (t - 3) ≤ 0`. -/
theorem bot_regular_m2_unique_d9 (t : ℕ) (ht : 2 ≤ t)
    (G : BookGraph (6*t + 9) 2 (3*t + 2)) (reg : ∀ v, G.deg v = 2*(t : ℤ) + 4) :
    t = 3 := by
  revert reg G
  rw [show 6*t + 9 = 4*2 + 6*t + 1 by omega, add_comm (3*t) 2]
  intro G reg
  have hp : ∀ v, G.deg v = 2*(2 : ℤ) + 2*t := fun v => by rw [reg]; ring
  let H := bot_regular_srg t 2 (by decide) G hp
  have roots : SRG.Roots (2*2 + 2*t) (2-1) (2+t) 1 (-(t + 2 : ℝ)) := by
    constructor <;> norm_num <;> ring
  have hk := (srg_krein_conditions H roots).2
  push_cast at hk
  have hu : t ≤ 3 := by
    exact_mod_cast (show (t : ℝ) ≤ 3 by nlinarith [sq_nonneg ((t : ℝ) - 3)])
  rcases (show t = 2 ∨ t = 3 by omega) with rfl | h
  · exact (gap6_bot_regular_impossible 2 (by decide) G hp).elim
  · exact h
