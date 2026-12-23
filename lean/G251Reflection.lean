import UnconditionalLargeRecordsLean

open Finset LargeRecords
open private LargeRecords.PackCert.cut LargeRecords.PackCert.keep LargeRecords.finBound
  LargeRecords.candidates LargeRecords.gapRow LargeRecords.mask from UnconditionalLargeRecordsLean

namespace G251Gap

/-- A pivot occupies one byte. The value 255 introduces the number of pentagons
and the remaining data for a cover by pentagons and cliques. -/
def decode : ℕ → ℕ → PackCert
  | 0, _ => .leaf 0 0
  | depth+1, bits =>
    let tag := bits &&& 255
    if tag == 255 then .leaf ((bits >>> 8) &&& 255) (bits >>> 16)
    else
      let len := (bits >>> 8) &&& 0xffffff
      .branch tag (decode depth ((bits >>> 32) % 2^len)) (decode depth (bits >>> (32+len)))

def start (g : ℕ) := LargeRecords.candidates 251 (LargeRecords.mask diffs251) g
def row (g : ℕ) := LargeRecords.gapRow 251 (LargeRecords.mask diffs251) g

private def removePair (g s u : ℕ) :=
  LargeRecords.PackCert.cut s (2^u ||| 2^(251+g-u))

/-- Each pivot discards its reflection as well. The take subtree bounds the
remaining independent set after the pivot has been chosen. -/
def check (g stop : ℕ) : PackCert → ℕ → Bool
  | .leaf _ _, s => s == stop
  | .branch u take skip, s =>
    take.check (row g) (LargeRecords.PackCert.cut s (row g u)) 16 &&
      check g stop skip (removePair g s u)

private structure Fits (g s : ℕ) (T U : Finset (Fin 251)) : Prop where
  size : T.card = 18
  sub : ∀ x ∈ T, s.testBit x.val
  free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (row g x.val).testBit y.val = false
  mirror : ∀ x ∈ T, ∃ y ∈ U, x.val + y.val = 251 + g

def Bound (g s : ℕ) : Prop :=
  ∀ T U, Fits g s T U → Fits g s U T → False

variable {g s u stop : ℕ} {T U : Finset (Fin 251)} {c : PackCert}

private theorem absent (ok : c.check (row g) (LargeRecords.PackCert.cut s (row g u)) 16)
    (h : Fits g s T U) (x : Fin 251) (hx : x ∈ T) : u ≠ x.val := by
  rintro rfl
  have cap : (T.erase x).card ≤ 16 := by
    apply LargeRecords.finBound ok
    · intro y hy
      obtain ⟨d,hy⟩ := mem_erase.mp hy
      exact LargeRecords.PackCert.keep (h.sub y hy) (h.free x hx y hy d.symm)
    intro y hy z hz
    exact h.free y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
  rw [card_erase_of_mem hx,h.size] at cap
  omega

private theorem prune (ok : c.check (row g) (LargeRecords.PackCert.cut s (row g u)) 16)
    (h : Fits g s T U) (r : Fits g s U T) : Fits g (removePair g s u) T U := by
  refine ⟨h.size, ?_, h.free, h.mirror⟩
  intro x hx
  obtain ⟨y,hy,sum⟩ := h.mirror x hx
  have a := absent ok h x hx
  have b := absent ok r y hy
  apply LargeRecords.PackCert.keep (h.sub x hx)
  rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_false_iff_not, decide_eq_false_iff_not]
  omega

theorem step (ok : check g stop c s) (rest : Bound g stop) : Bound g s := by
  induction c generalizing s with
  | leaf j bits =>
    rw [check, beq_iff_eq] at ok
    exact ok.symm ▸ rest
  | branch u take skip _ ih =>
    rw [check, Bool.and_eq_true] at ok
    intro T U h r
    exact ih ok.2 T U (prune ok.1 h r) (prune ok.1 r h)

theorem empty (g : ℕ) : Bound g 0 := by
  intro T U h _
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [h.size]; decide +kernel)
  simpa using h.sub x hx

end G251Gap
