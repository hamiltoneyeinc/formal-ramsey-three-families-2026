import G251Reflection

open Finset LargeRecords
open private LargeRecords.PackCert.cut LargeRecords.PackCert.keep LargeRecords.PackCert.count
  LargeRecords.PackCert.clique LargeRecords.PackCert.cliqueBound LargeRecords.PackCert.sound
  LargeRecords.candidates LargeRecords.mask LargeRecords.lookup LargeRecords.forward
  LargeRecords.backward forwardGap from UnconditionalLargeRecordsLean

namespace G252Gap

/-- Multiplication by 23 permutes the residues and makes 1 and 2 red differences. -/
def diffs : List ℕ := diffs252.map fun d => 23 * d % 252

def start (g : ℕ) := LargeRecords.candidates 252 (LargeRecords.mask diffs) g

/-- Two consecutive periods of red differences and the interval of forbidden
separations about 252. Bit 252 - x + y describes the pair x, y. -/
private def table (g : ℕ) :=
  let m := LargeRecords.mask diffs
  (m % 2^252) ||| (m <<< 252) ||| ((2^(g+g-1)-1) <<< (253-g))

def row (g x : ℕ) := Nat.shiftRight (table g) (Nat.sub 252 x)

theorem separated {g : ℕ} {x y : Fin 252} (hi : g ≤ 13) (ne : x ≠ y)
    (red : circulantRed diffs x y = false) (sep : g ≤ min (y-x).val (x-y).val) :
    (row g x.val).testBit y.val = false := by
  obtain ⟨a,b⟩ := le_min_iff.mp sep
  change (table g >>> (252-x.val)).testBit y.val = false
  simp only [table, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, LargeRecords.lookup,
    Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  rcases ne.lt_or_gt with lt|lt
  · rw [forwardGap lt] at a
    rw [LargeRecords.forward lt] at red
    refine ⟨⟨fun h => by omega,fun _ => ?_⟩,fun _ => by omega⟩
    rwa [show 252 - x.val + y.val - 252 = y.val - x.val by omega]
  rw [forwardGap lt] at b
  rw [LargeRecords.backward lt] at red
  refine ⟨⟨fun _ => ?_,fun h => by omega⟩,fun _ => by omega⟩
  rwa [show 252 - x.val + y.val = 252 - (x.val - y.val) by omega]

private def one (x : ℕ) := Nat.shiftLeft 1 x
private def byte (b : ℕ) := Nat.land b 255

/-- In a clique word each vertex restricts its successors to its neighbors. -/
private def pair (g b : ℕ) :=
  Nat.lor (one (byte b)) (Nat.land (row g (byte b)) (one (byte (Nat.shiftRight b 8))))

private def triple (g b : ℕ) :=
  Nat.lor (one (byte b)) (Nat.land (row g (byte b)) (pair g (Nat.shiftRight b 8)))

private def blocks (piece : ℕ → ℕ) (width : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => Nat.lor (piece b) (blocks piece width k (Nat.shiftRight b width))

private def minus (s m : ℕ) := Nat.xor s (Nat.land s m)

/-- The first two bytes count pairs and triples. The remaining cover consists
of five-cycles and cliques of arbitrary order. A singleton is a doubled pair. -/
def packed (g : ℕ) : PackCert → ℕ → ℕ → Bool
  | .leaf j bits, s, k =>
    let p := byte bits
    let t := byte (Nat.shiftRight bits 8)
    let b := Nat.shiftRight bits 16
    let a := Nat.shiftRight b (Nat.mul 16 p)
    let r := minus s (Nat.lor (blocks (pair g) 16 p b) (blocks (triple g) 24 t a))
    let pt := Nat.add p t
    Nat.ble pt k && (Nat.beq r 0 ||
      (PackCert.leaf j (Nat.shiftRight a (Nat.mul 24 t))).check (row g) r (Nat.sub k pt))
  | .branch u l r, s, k =>
    let rest := minus s (one u)
    k != 0 && packed g l (minus rest (row g u)) (k-1) && packed g r rest k

section
variable {g s k : ℕ} {T : Finset ℕ}

private theorem subadd (T : Finset ℕ) (x y : ℕ) :
    LargeRecords.PackCert.count T (Nat.lor x y) ≤
      LargeRecords.PackCert.count T x + LargeRecords.PackCert.count T y := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  change z ∈ T.filter (fun i => (x ||| y).testBit i) at hz
  simp only [mem_filter, Nat.testBit_or, Bool.or_eq_true] at hz
  exact mem_union.mpr (hz.2.imp (fun h => mem_filter.mpr ⟨hz.1,h⟩)
    (fun h => mem_filter.mpr ⟨hz.1,h⟩))

private theorem blocksBound {piece : ℕ → ℕ}
    (cap : ∀ b, LargeRecords.PackCert.count T (piece b) ≤ 1) (w n b : ℕ) :
    LargeRecords.PackCert.count T (blocks piece w n b) ≤ n := by
  induction n generalizing b with
  | zero => simp [blocks, LargeRecords.PackCert.count]
  | succ n ih =>
    rw [blocks]
    exact (subadd _ _ _).trans ((Nat.add_le_add (cap _) (ih _)).trans_eq (Nat.add_comm 1 n))

private theorem packedBound {c : PackCert} (ok : packed g c s k)
    (sub : ∀ x ∈ T, s.testBit x)
    (free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (row g x).testBit y = false) :
    T.card ≤ k := by
  induction c generalizing T s k with
  | leaf j bits =>
    let p := byte bits
    let t := byte (Nat.shiftRight bits 8)
    let b := Nat.shiftRight bits 16
    let a := Nat.shiftRight b (Nat.mul 16 p)
    let m := Nat.lor (blocks (pair g) 16 p b) (blocks (triple g) 24 t a)
    let R := T.filter (fun x => (minus s m).testBit x)
    have pow (x) : one x = 2^x := Nat.one_shiftLeft _
    have pairCap (z) : LargeRecords.PackCert.count T (pair g z) ≤ 1 := by
      simpa only [LargeRecords.PackCert.clique, pair, pow, byte]
        using! LargeRecords.PackCert.cliqueBound T free 2 z
    have triCap (z) : LargeRecords.PackCert.count T (triple g z) ≤ 1 := by
      simpa only [LargeRecords.PackCert.clique, triple, pair, pow, byte]
        using! LargeRecords.PackCert.cliqueBound T free 3 z
    have small : LargeRecords.PackCert.count T m ≤ p+t :=
      (subadd _ _ _).trans (Nat.add_le_add (blocksBound pairCap 16 p b) (blocksBound triCap 24 t a))
    rw [packed, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at ok
    have rem : R.card ≤ k-(p+t) := by
      rcases ok.2 with empty|check
      · change minus s m = 0 at empty
        simp [R, empty]
      apply LargeRecords.PackCert.sound check
      · exact fun _ h => (mem_filter.mp h).2
      exact fun _ hx _ hy => free _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    have split : T.card ≤ LargeRecords.PackCert.count T m + R.card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro x hx
      by_cases h : m.testBit x
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,
        LargeRecords.PackCert.keep (sub x hx) (Bool.eq_false_iff.mpr h)⟩)
    have budget : p+t ≤ k := ok.1
    omega
  | branch u take skip takeIH skipIH =>
    rw [packed, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne] at ok
    have pow : one u = 2^u := Nat.one_shiftLeft _
    by_cases hu : u ∈ T
    · have h : (T.erase u).card ≤ k-1 := by
        apply takeIH ok.1.2 _ (fun x hx y hy => free x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
        intro x hx
        obtain ⟨d,hx⟩ := mem_erase.mp hx
        apply LargeRecords.PackCert.keep _ (free u hu x hx d.symm)
        exact LargeRecords.PackCert.keep (sub x hx) (show (one u).testBit x = false by simp [pow,d.symm])
      rw [card_erase_of_mem hu] at h
      have := ok.1.1
      omega
    apply skipIH ok.2 _ free
    intro x hx
    have d : u ≠ x := fun e => hu (e ▸ hx)
    exact LargeRecords.PackCert.keep (sub x hx) (show (one u).testBit x = false by simp [pow,d])

end

private def removePair (g s u : ℕ) :=
  LargeRecords.PackCert.cut s (2^u ||| 2^(252+g-u))

/-- Each pivot discards its reflection as well. The take subtree bounds the
remaining independent set after the pivot has been chosen. -/
def check (g stop : ℕ) : PackCert → ℕ → Bool
  | .leaf _ _, s => s == stop
  | .branch u take skip, s =>
    packed g take (LargeRecords.PackCert.cut s (row g u)) 15 &&
      check g stop skip (removePair g s u)

private structure Fits (g s : ℕ) (T U : Finset (Fin 252)) : Prop where
  size : T.card = 17
  sub : ∀ x ∈ T, s.testBit x.val
  free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (row g x.val).testBit y.val = false
  mirror : ∀ x ∈ T, ∃ y ∈ U, x.val + y.val = 252 + g

def Bound (g s : ℕ) : Prop :=
  ∀ T U, Fits g s T U → Fits g s U T → False

variable {g s u stop : ℕ} {T U : Finset (Fin 252)} {c : PackCert}

private theorem absent (ok : packed g c (LargeRecords.PackCert.cut s (row g u)) 15)
    (h : Fits g s T U) (x : Fin 252) (hx : x ∈ T) : u ≠ x.val := by
  rintro rfl
  have cap : (T.erase x).card ≤ 15 := by
    rw [← card_image_of_injective _ Fin.val_injective]
    apply packedBound ok
    · intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨d,hy⟩ := mem_erase.mp hy
      exact LargeRecords.PackCert.keep (h.sub y hy) (h.free x hx y hy d.symm)
    intro i hi j hj d
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact h.free y (mem_of_mem_erase hy) z (mem_of_mem_erase hz) (fun e => d (congrArg Fin.val e))
  rw [card_erase_of_mem hx,h.size] at cap
  omega

private theorem prune (ok : packed g c (LargeRecords.PackCert.cut s (row g u)) 15)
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

end G252Gap
