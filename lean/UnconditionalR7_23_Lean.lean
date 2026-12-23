import G251Gap3
import G251Gap5
import G251Gap6
import G251Gap7
import G251SmallGaps
import ClassicalWorldRecordsAndHigherLifts

open Finset G251Gap
open private G251Gap.Fits.mk from G251Reflection
open private LargeRecords.candidates LargeRecords.PackCert.keep LargeRecords.lookup
  LargeRecords.forward LargeRecords.rowGap LargeRecords.loopless LargeRecords.symmetric
  LargeRecords.swapColors redDifference from UnconditionalLargeRecordsLean

private theorem diffSymm251 :
    ∀ i : Fin 251, diffs251.contains i.val = diffs251.contains (251-i.val) := by
  decide +kernel

private theorem gapBound (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 251/20)
    (blue : diffs251.contains i = false) : Bound i (start i) := by
  have excluded : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 10 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
      exact Bool.false_ne_true (blue.symm.trans (by decide +kernel))
  have cases : i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound_g3
  · exact bound_g5
  · exact bound_g6
  · exact bound_g7
  · exact bound_g8
  · exact bound_g11
  · exact bound_g12

private theorem candidate251 {g x : Fin 251} (a : 2*g.val ≤ x.val) (b : x.val ≤ 251-g.val)
    (r : diffs251.contains x.val = false) (t : diffs251.contains (x.val-g.val) = false) :
    (start g.val).testBit x.val := by
  unfold start LargeRecords.candidates
  apply LargeRecords.PackCert.keep
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    LargeRecords.lookup, r, t]
  simp [a]

/-- Reflection about the midpoint of the minimum gap exchanges the two endpoints.
The other eighteen vertices and their reflections obey the same separation bound. -/
theorem g251_noBlue (T : Finset (Fin 251)) (ht : T.card = 20) :
    ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red251 x y = false) := by
  apply circulant_noBlue_of_gap_bounds diffs251 (by decide +kernel) _ T ht
  intro g lo hi blue S size sub free
  have sum (x) (hx : x ∈ S) : x.val + (g-x).val = 251 + g.val := by
    have := (sub x hx).1
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  have cand (x) (hx : x ∈ S) :
      (start g.val).testBit x.val ∧ (start g.val).testBit (g-x).val := by
    obtain ⟨a,b,r,t⟩ := sub x hx
    rw [LargeRecords.forward (show g < x by omega)] at t
    have eq := sum x hx
    refine ⟨candidate251 a b r t, candidate251 (by omega) (by omega) ?_ ?_⟩
    · rw [show (g-x).val = 251-(x.val-g.val) by omega]
      exact (diffSymm251 ⟨x.val-g.val,by omega⟩).symm.trans t
    rw [show (g-x).val-g.val = 251-x.val by omega]
    exact (diffSymm251 x).symm.trans r
  apply gapBound g.val lo hi blue S (S.image (g-·))
  · refine G251Gap.Fits.mk size (fun x hx => (cand x hx).1) ?_ ?_
    · intro x hx y hy d
      exact LargeRecords.rowGap d (free x hx y hy d).1 (free x hx y hy d).2
    intro x hx
    exact ⟨_,mem_image_of_mem _ hx,sum x hx⟩
  refine G251Gap.Fits.mk (by rw [card_image_of_injective S sub_right_injective, size]) ?_ ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (cand y hy).2
  · intro x hx y hy d
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨red,sep⟩ := free v hv u hu (fun e => d (congrArg (g-·) e.symm))
    apply LargeRecords.rowGap d
    · rw [redDifference, sub_sub_sub_cancel_left]
      rwa [redDifference] at red
    rwa [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ⟨y,hy,(Nat.add_comm _ _).trans (sum y hy)⟩

def G251 : CliqueGraph 251 4 20 where
  red := red251
  loopless := LargeRecords.loopless diffs251 (by decide +kernel)
  symm := LargeRecords.symmetric diffs251 diffSymm251
  noRed := g251_k4_free
  noBlue := g251_noBlue

theorem r_7_23_ge_1256 : Nonempty (CliqueGraph 1255 7 23) :=
  r_7_23_ge_1256_of_noBlue g251_noBlue

theorem r_3_4_23_ge_1507 : Nonempty (Color3Graph 1506 4 3 23) := by
  obtain ⟨G⟩ := r_3_s_m_add_3_six_copy 4 20 251 (by decide +kernel) ⟨G251⟩
  exact LargeRecords.swapColors G

theorem r_8_23_ge_1256 : Nonempty (CliqueGraph 1255 8 23) :=
  r_8_k_add_3_five_copy 20 251 (by decide +kernel) ⟨G251⟩

theorem r_9_23_ge_1507 : Nonempty (CliqueGraph 1506 9 23) :=
  r_9_k_add_3_six_copy 20 251 (by decide +kernel) ⟨G251⟩
