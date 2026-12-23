import UniversalRamsey

/-!
# Pure-kernel bitmask witness verifier for off-diagonal book Ramsey graphs

Given an adjacency table encoded as `N` bitmasks `adj : Fin N → ℕ`,
a single Boolean check (`checkBookGraph N m s adj = true`) establishes
`Nonempty (UniversalCompass.BookGraph N m s)` with zero `sorry` and zero
`native_decide`, using only `[propext, Classical.choice, Quot.sound]`.
-/

open UniversalCompass Finset

namespace BookWitnessChecker

/-- Test whether edge `(i, j)` is red in the bitmask representation. -/
def bit (adj : Fin N → ℕ) (i j : Fin N) : Bool :=
  (adj i).testBit j.val

/-- Count common red neighbors of `i` and `j`. -/
def commonRed (N : ℕ) (adj : Fin N → ℕ) (i j : Fin N) : ℕ :=
  (List.finRange N).countP fun k => bit adj i k && bit adj k j

/-- Count common blue neighbors of `i` and `j` (excluding `i` and `j`). -/
def commonBlue (N : ℕ) (adj : Fin N → ℕ) (i j : Fin N) : ℕ :=
  (List.finRange N).countP fun k =>
    k != i && k != j && !(bit adj i k) && !(bit adj k j)

/-- Complete executable Boolean certificate checker for `BookGraph N m s`. -/
def checkBook (N m s : ℕ) (adj : Fin N → ℕ) : Bool :=
  (List.finRange N).all fun i =>
    !(bit adj i i) &&
    (List.finRange N).all fun j =>
      (bit adj i j == bit adj j i) &&
      (if i == j then true
       else if bit adj i j then commonRed N adj i j < m
       else commonBlue N adj i j < s)

private lemma list_countP_eq_finset_sum {N : ℕ} (p : Fin N → Bool) :
    (((List.finRange N).countP p : ℕ) : ℤ) =
      ∑ k : Fin N, if p k then (1 : ℤ) else 0 := by
  rw [List.countP_eq_length_filter]
  have hnodup : (List.finRange N).Nodup := List.nodup_finRange N
  have h1 : ((List.finRange N).filter p).length =
      (Finset.univ.filter fun k : Fin N => p k = true).card := by
    rw [← List.toFinset_card_of_nodup (hnodup.filter p)]
    congr 1
    ext k
    simp
  rw [h1, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by cases p k <;> simp

/-- Pure-kernel bridge from `checkBook N m s adj = true` to `BookGraph N m s`. -/
theorem bookGraph_of_check {N m s : ℕ} (adj : Fin N → ℕ)
    (hok : checkBook N m s adj = true) :
    Nonempty (BookGraph N m s) := by
  have hall : ∀ i : Fin N,
      bit adj i i = false ∧
      ∀ j : Fin N,
        bit adj i j = bit adj j i ∧
        (i ≠ j →
          if bit adj i j = true then commonRed N adj i j < m
          else commonBlue N adj i j < s) := by
    intro i
    have hi := List.all_eq_true.mp hok i (List.mem_finRange i)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      beq_iff_eq] at hi
    refine ⟨hi.1, fun j => ?_⟩
    have hj := hi.2 j (List.mem_finRange j)
    refine ⟨hj.1, fun hne => ?_⟩
    have h2 := hj.2
    rw [if_neg hne] at h2
    split_ifs at h2 ⊢ <;> simpa using h2
  refine ⟨{
    A := fun i j => if bit adj i j then 1 else 0
    symm := fun i j => by rw [(hall i).2 j |>.1]
    loopless := fun i => by simp [(hall i).1]
    zero_one := fun i j => by cases bit adj i j <;> simp
    red_book := fun i j hne hred => by
      have hb : bit adj i j = true := by
        cases h : bit adj i j <;> simp [h] at hred ⊢
      have hlt := ((hall i).2 j).2 hne
      rw [if_pos hb] at hlt
      have hsum :
          (∑ k : Fin N, (if bit adj i k then (1 : ℤ) else 0) *
            (if bit adj k j then (1 : ℤ) else 0)) =
          (commonRed N adj i j : ℤ) := by
        unfold commonRed
        rw [list_countP_eq_finset_sum]
        exact Finset.sum_congr rfl fun k _ => by
          cases bit adj i k <;> cases bit adj k j <;> simp
      rw [hsum]
      omega
    blue_book := fun i j hne hblue => by
      have hb : bit adj i j = false := by
        cases h : bit adj i j <;> simp [h] at hblue ⊢
      have hlt := ((hall i).2 j).2 hne
      rw [if_neg (by simp [hb])] at hlt
      have hsum :
          (∑ k : Fin N,
            if k ≠ i ∧ k ≠ j ∧ (if bit adj i k then (1 : ℤ) else 0) = 0 ∧
               (if bit adj k j then (1 : ℤ) else 0) = 0 then (1 : ℤ) else 0) =
          (commonBlue N adj i j : ℤ) := by
        unfold commonBlue
        rw [list_countP_eq_finset_sum]
        exact Finset.sum_congr rfl fun k _ => by
          by_cases hki : k = i <;> by_cases hkj : k = j <;>
            cases h1 : bit adj i k <;> cases h2 : bit adj k j <;>
            simp_all
      rw [hsum]
      omega
  }⟩

/-- Fast self-test on the unique 5-cycle witness for `R(B_1, B_1) > 5` (`BookGraph 5 1 1`). -/
private def c5Adj : Fin 5 → ℕ
  | ⟨0, _⟩ => 0b10010
  | ⟨1, _⟩ => 0b00101
  | ⟨2, _⟩ => 0b01010
  | ⟨3, _⟩ => 0b10100
  | ⟨4, _⟩ => 0b01001

theorem c5_book_1_1_witness : Nonempty (BookGraph 5 1 1) :=
  bookGraph_of_check c5Adj (by decide +kernel)

end BookWitnessChecker
