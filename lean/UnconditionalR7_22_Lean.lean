import G252Gap3A
import G252Gap3B
import G252Gap3C
import G252Gap3D
import G252Gap3E
import G252Gap3F
import G252Gap3G
import G252Gap3H
import G252Gap5A
import G252Gap5B
import G252Gap5C
import G252Gap5D
import G252Gap5E
import G252Gap5F
import G252Gap5G
import G252Gap5H
import G252Gap6
import G252SmallGaps
import ClassicalWorldRecordsAndHigherLifts
import Mathlib.Data.ZMod.Defs

open Finset G252Gap
open private G252Gap.Fits.mk from G252Reflection
open private LargeRecords.candidates LargeRecords.PackCert.keep LargeRecords.lookup
  LargeRecords.forward LargeRecords.loopless LargeRecords.symmetric
  LargeRecords.swapColors redDifference from UnconditionalLargeRecordsLean

private def stride : Fin 252 ≃ Fin 252 where
  toFun x := 23 * x
  invFun x := 11 * x
  left_inv x := by
    change 11 * (23 * x) = x
    rw [← Fin.mul_assoc, show (11 : Fin 252) * 23 = 1 by decide +kernel, Fin.one_mul]
  right_inv x := by
    change 23 * (11 * x) = x
    rw [← Fin.mul_assoc, show (23 : Fin 252) * 11 = 1 by decide +kernel, Fin.one_mul]

private def red252_iso : Fin 252 → Fin 252 → Bool := circulantRed diffs

private theorem stride_red (x y : Fin 252) :
    red252_iso (stride x) (stride y) = red252 x y := by
  have indexed : ∀ i : Fin 252, diffs.contains (23 * i).val = diffs252.contains i.val := by
    decide +kernel
  rw [red252_iso, red252, redDifference, redDifference]
  change diffs.contains (23 * y - 23 * x).val = _
  rw [← mul_sub, indexed]

private theorem diffSymm252 :
    ∀ i : Fin 252, diffs.contains i.val = diffs.contains (252-i.val) := by
  decide +kernel

private theorem gapBound (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 252/19)
    (blue : diffs.contains i = false) : Bound i (start i) := by
  have excluded : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
      exact Bool.false_ne_true (blue.symm.trans (by decide +kernel))
  have cases : i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound_g3A (bound_g3B (bound_g3C (bound_g3D (bound_g3E (bound_g3F (bound_g3G bound_g3H))))))
  · exact bound_g5A (bound_g5B (bound_g5C (bound_g5D (bound_g5E (bound_g5F (bound_g5G bound_g5H))))))
  · exact bound_g6
  · exact bound_g9
  · exact bound_g10
  · exact bound_g11
  · exact bound_g12
  · exact bound_g13

private theorem candidate252 {g x : Fin 252} (a : 2*g.val ≤ x.val) (b : x.val ≤ 252-g.val)
    (r : diffs.contains x.val = false) (t : diffs.contains (x.val-g.val) = false) :
    (start g.val).testBit x.val := by
  unfold start LargeRecords.candidates
  apply LargeRecords.PackCert.keep
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    LargeRecords.lookup, r, t]
  simp [a]

/-- Reflection about the midpoint of the minimum gap exchanges the two endpoints.
The other seventeen vertices and their reflections obey the same separation bound. -/
private theorem iso_noBlue (T : Finset (Fin 252)) (ht : T.card = 19) :
    ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red252_iso x y = false) := by
  apply circulant_noBlue_of_gap_bounds diffs (by decide +kernel) _ T ht
  intro g lo hi blue S size sub free
  have sum (x) (hx : x ∈ S) : x.val + (g-x).val = 252 + g.val := by
    have := (sub x hx).1
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  have cand (x) (hx : x ∈ S) :
      (start g.val).testBit x.val ∧ (start g.val).testBit (g-x).val := by
    obtain ⟨a,b,r,t⟩ := sub x hx
    rw [LargeRecords.forward (show g < x by omega)] at t
    have eq := sum x hx
    refine ⟨candidate252 a b r t, candidate252 (by omega) (by omega) ?_ ?_⟩
    · rw [show (g-x).val = 252-(x.val-g.val) by omega]
      exact (diffSymm252 ⟨x.val-g.val,by omega⟩).symm.trans t
    rw [show (g-x).val-g.val = 252-x.val by omega]
    exact (diffSymm252 x).symm.trans r
  apply gapBound g.val lo hi blue S (S.image (g-·))
  · refine G252Gap.Fits.mk size (fun x hx => (cand x hx).1) ?_ ?_
    · intro x hx y hy d
      exact separated hi d (free x hx y hy d).1 (free x hx y hy d).2
    intro x hx
    exact ⟨_,mem_image_of_mem _ hx,sum x hx⟩
  refine G252Gap.Fits.mk (by rw [card_image_of_injective S sub_right_injective, size]) ?_ ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (cand y hy).2
  · intro x hx y hy d
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨red,sep⟩ := free v hv u hu (fun e => d (congrArg (g-·) e.symm))
    apply separated hi d
    · rw [redDifference, sub_sub_sub_cancel_left]
      rwa [redDifference] at red
    rwa [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ⟨y,hy,(Nat.add_comm _ _).trans (sum y hy)⟩

/-- The inverse stride is 11 since 23 · 11 = 253. Transporting a blue
set by the stride preserves its cardinality and multiplies differences by 23. -/
theorem g252_noBlue (T : Finset (Fin 252)) (ht : T.card = 19) :
    ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red252 x y = false) := by
  intro blue
  apply iso_noBlue (T.image stride) (by rw [card_image_of_injective _ stride.injective, ht])
  intro x hx y hy d
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [stride_red]
  exact blue i hi j hj (fun e => d (congrArg stride e))

def G252 : CliqueGraph 252 4 19 where
  red := red252
  loopless := LargeRecords.loopless diffs252 (by decide +kernel)
  symm := LargeRecords.symmetric diffs252 (by decide +kernel)
  noRed := g252_k4_free
  noBlue := g252_noBlue

theorem r_7_22_ge_1261 : Nonempty (CliqueGraph 1260 7 22) :=
  r_7_22_ge_1261_of_noBlue g252_noBlue

theorem r_3_4_22_ge_1513 : Nonempty (Color3Graph 1512 4 3 22) := by
  obtain ⟨G⟩ := r_3_s_m_add_3_six_copy 4 19 252 (by decide +kernel) ⟨G252⟩
  exact LargeRecords.swapColors G

theorem r_8_22_ge_1261 : Nonempty (CliqueGraph 1260 8 22) :=
  r_8_k_add_3_five_copy 19 252 (by decide +kernel) ⟨G252⟩

theorem r_9_22_ge_1513 : Nonempty (CliqueGraph 1512 9 22) :=
  r_9_k_add_3_six_copy 19 252 (by decide +kernel) ⟨G252⟩
