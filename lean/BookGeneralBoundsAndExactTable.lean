import UniversalRamsey
import BookSRGAndVarianceBounds
import Gap3UnconditionalAndSymplecticExact
import BookPaleyExactFamilies
import BookB1ExactTheorem

/-!
# Off-diagonal book Ramsey bounds

Rousseau–Sheehan (1978) obtained a quadratic bound for two books.
For the related cycle–book problem see Faudree–Rousseau–Sheehan (1978).
-/

open UniversalCompass Finset

namespace UniversalCompass.BookGraph

/-- Complement the edges off the diagonal, leaving the diagonal zero. -/
def swap {N m n : ℕ} (G : BookGraph N m n) : BookGraph N n m where
  A i j := if i = j then 0 else 1 - G.A i j
  symm i j := by simp only [@eq_comm _ i j, G.symm i j]
  loopless i := by simp
  zero_one i j := by
    have := G.zero_one i j
    split <;> omega
  red_book i j hij h := by
    rw [if_neg hij] at h
    refine le_trans (sum_le_sum ?_) (G.blue_book i j hij (by omega))
    intro k _
    rcases G.zero_one i k with a | a <;> rcases G.zero_one k j with b | b <;>
      simp [a, b]
    all_goals split_ifs <;> omega
  blue_book i j hij h := by
    rw [if_neg hij] at h
    refine le_trans (sum_le_sum ?_) (G.red_book i j hij (by omega))
    intro k _
    rcases G.zero_one i k with a | a <;> rcases G.zero_one k j with b | b <;>
      simp [a, b]
    all_goals split_ifs <;> omega

/-- Avoiding a book also excludes each larger book of the same colour. -/
def mono {N m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (G : BookGraph N m n) :
    BookGraph N m' n' :=
  { G with
    red_book := fun i j h e => (G.red_book i j h e).trans (by omega)
    blue_book := fun i j h e => (G.blue_book i j h e).trans (by omega) }

/-- The induced colouring on the first N' vertices. -/
def restrict {N N' m n : ℕ} (hN : N' ≤ N) (G : BookGraph N m n) : BookGraph N' m n := by
  let e := Fin.castLEEmb hN
  have hs (f : Fin N → ℤ) (hf : ∀ k, 0 ≤ f k) : ∑ k, f (e k) ≤ ∑ k, f k := by
    rw [← sum_map]
    exact sum_le_univ_sum_of_nonneg hf
  refine ⟨fun i j => G.A (e i) (e j), fun i j => G.symm _ _, fun i => G.loopless _,
    fun i j => G.zero_one _ _, ?_, ?_⟩
  · intro i j hij h
    refine le_trans ?_ (G.red_book _ _ (e.injective.ne hij) h)
    refine hs (fun k => G.A (e i) k * G.A k (e j)) fun k => ?_
    exact mul_nonneg (by have := G.zero_one (e i) k; omega)
      (by have := G.zero_one k (e j); omega)
  · intro i j hij h
    refine le_trans ?_ (G.blue_book _ _ (e.injective.ne hij) h)
    simpa only [Ne, e.injective.eq_iff] using
      hs (fun k => if k ≠ e i ∧ k ≠ e j ∧ G.A (e i) k = 0 ∧ G.A k (e j) = 0
                   then 1 else 0) (by intro k; split <;> decide)

end UniversalCompass.BookGraph

theorem IsExactBook.symm {m n r : ℕ} : IsExactBook m n r → IsExactBook n m r :=
  fun ⟨hl, hu⟩ => ⟨hl.map BookGraph.swap, fun G => hu G.swap⟩

/-! ## Quadratic upper bounds -/

/-- The Rousseau–Sheehan inequality, with no regularity assumption. -/
theorem r_book_general_quadratic_le (m n N : ℕ) (hN : 2 ≤ N)
    (hquad : ((n : ℤ) - m) ^ 2 < 3 * ((N : ℤ) - 1) * ((N : ℤ) - 2 * (m + n) - 1)) :
    BookGraph N m n → False := by
  intro G
  have hb := book_goodman_variance_bound N m n G
  have he := (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hb
  linarith only [he, mul_lt_mul_of_pos_left hquad (show (0 : ℤ) < N by omega)]

private theorem book_offset_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (hd : (n - m) ^ 2 < 3 * (2 * (m + n) + 1 + k) * (k + 1)) :
    BookGraph (2 * (m + n) + 2 + k) m n → False := by
  apply r_book_general_quadratic_le _ _ _ (by omega)
  have hi := Int.ofNat_lt.mpr hd
  push_cast [Nat.cast_sub hmn] at hi ⊢
  linarith only [hi]

theorem r_book_le_two_sum_add_three (m n : ℕ) (hmn : m ≤ n)
    (hd : (n - m) ^ 2 < 12 * (m + n + 1)) :
    BookGraph (2 * (m + n) + 3) m n → False :=
  book_offset_le hmn 1 (by linarith only [hd])

theorem r_book_le_two_sum_add_four (m n : ℕ) (hmn : m ≤ n)
    (hd : (n - m) ^ 2 < 18 * (m + n) + 27) :
    BookGraph (2 * (m + n) + 4) m n → False :=
  book_offset_le hmn 2 (by linarith only [hd])

theorem r_book_universal_explicit_le (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    BookGraph (2 * (m + n) + 2 + (n - m) ^ 2 / (6 * (m + n))) m n → False := by
  apply book_offset_le hmn
  have h (q : ℕ) : 6 * (m + n) ≤ 3 * (2 * (m + n) + 1 + q) := by omega
  exact (Nat.lt_mul_div_succ _ (show 0 < 6 * (m + n) by omega)).trans_le
    (Nat.mul_le_mul_right _ (h _))

/-! ## Gap three and small book Ramsey numbers -/

theorem r_book_3_6_le_19 : BookGraph 19 3 6 → False :=
  r_book_gap3_unconditional_le 3 (by decide) (by decide +kernel)

theorem r_book_4_7_le_23 : BookGraph 23 4 7 → False :=
  r_book_gap3_unconditional_le 4 (by decide) (by decide +kernel)

theorem r_book_5_8_le_27 : BookGraph 27 5 8 → False :=
  r_book_gap3_unconditional_le 5 (by decide) (by decide +kernel)

theorem r_book_6_9_le_31 : BookGraph 31 6 9 → False :=
  r_book_gap3_unconditional_le 6 (by decide) (by decide +kernel)

theorem r_book_4_4_exact : IsExactBook 4 4 18 :=
  r_book_diagonal_paley_exact 17 (Nat.Prime.isPrimePow (by norm_num)) rfl

/-- The Kneser graph on the two-element subsets of a seven-element set. -/
theorem r_book_4_7_ge_22 : Nonempty (BookGraph 21 4 7) :=
  r_book_4_6_exact.1.map (BookGraph.mono le_rfl (by decide))

/-! ## Avoiding colourings on two cyclic classes

For N = 2t, the vertices are two copies of ℤ/tℤ. Bits of a and c specify the red
differences within each copy. Bits of b give the differences from the first copy
to the second, so the opposite block uses the transpose.
-/

private def cyclicBlocks {N : ℕ} (a b c : ℕ) (i j : Fin N) : ℤ :=
  let t := N / 2
  let entry := fun (row u v : ℕ) => if row.testBit ((v + N - u) % t) then (1 : ℤ) else 0
  if i.val < t then entry (if j.val < t then a else b) i.val j.val
  else if j.val < t then entry b j.val i.val else entry c i.val j.val

theorem r_book_3_6_exact : IsExactBook 3 6 19 := by
  refine ⟨⟨cyclicBlocks 0xcc 0xb 0x132, ?_, ?_, ?_, ?_, ?_⟩,
    r_book_3_6_le_19⟩ <;> decide +kernel

theorem r_book_5_6_exact : IsExactBook 5 6 23 := by
  refine ⟨⟨cyclicBlocks 0x294 0x37 0x56a, ?_, ?_, ?_, ?_, ?_⟩,
    r_book_gap1_le 5 (by decide)⟩ <;> decide +kernel

theorem r_book_5_7_exact : IsExactBook 5 7 25 := by
  refine ⟨⟨cyclicBlocks 0xb1a 0x1b 0x6ac, ?_, ?_, ?_, ?_, ?_⟩,
    r_book_gap2_le 5 (by decide) (by decide)⟩ <;> decide +kernel

theorem r_book_5_8_exact : IsExactBook 5 8 27 := by
  refine ⟨⟨cyclicBlocks 0xb34 0x4f 0x14ca, ?_, ?_, ?_, ?_, ?_⟩,
    r_book_5_8_le_27⟩ <;> decide +kernel

theorem r_book_6_9_exact : IsExactBook 6 9 31 := by
  refine ⟨⟨cyclicBlocks 0x1668 0x46b 0x6996, ?_, ?_, ?_, ?_, ?_⟩,
    r_book_6_9_le_31⟩ <;> decide +kernel
