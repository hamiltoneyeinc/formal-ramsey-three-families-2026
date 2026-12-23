import ClassicalWorldRecordsAndHigherLifts
import ClassicalPentagonRecordsLean
import AntiHeptagonDeletion
import UnconditionalLargeRecordsLean
import UnconditionalR7_23_Lean
import UnconditionalR7_22_Lean
import UnconditionalR5_23_Lean
import UnconditionalR5_22_Lean
import ConditionalR7_23_24_Lean
import UniversalCopyLiftsAllS
import ClassicalAllSObstructionsAndDeletions

/-! # Ordered pentagons and Ramsey lower bounds

The graph on 140 vertices is triangle-free. Deleting 62 pairs leaves 716
vertices and meets every rotation of every bad ordered pentagon. Only the
independence bound is needed to deduce the six Ramsey bounds from this graph.
-/

open private scan scanned small large smallBit largeBit emptyBits Checked start
  from ConditionalR7_23_24_Lean
open private both from AntiHeptagonDeletion
open private swapFirst from UniversalCopyLiftsAllS

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Adjacency rows in the chosen order, with vertex zero in the low bit. -/
private def rows140 : ℕ :=
  ([
    0x21000201000003101008000040100858bc8, 0x10400808002000808004040102004281bc8,
    0x20100040410400002010008800810089bc8, 0x88a20004001008004020090008008102427,
    0x20a20004001008004020090008008019bc0, 0x10010100204010040100402010080019bc8,
    0xc0001002040104080800101000401102437, 0x46080420008020020080204004020024037,
    0xc0004010820040000201020080040424437, 0x44002080080200600402000421000006437,
    0x12080420008020020080204004020089b48, 0x88048000100880010040800200202006437,
    0x89000201000003101008000040100942436, 0x120040108200400002010200800406a1a48,
    0x20801002040104080800101000401158b80, 0x44400808002000808004040102004224435,
    0x461000404104000020100088008102a4031, 0x2880208008020060040200042100015a180,
    0x562200040010080040200900080082a5001, 0x88810100204010040100402010080152406,
    0x160480001008800100408002002022a5048, 0xa888042000802002008020400402015a002,
    0x04100040410400010040813121032802100, 0x00802080080200440100404e0808d401001,
    0x08400808002000901008012120272804040, 0x40080420008020004020084c08585500800,
    0x03000201000003200402013085032808002, 0x0000401082004000201000a120770840018,
    0x1004800010088002008020465008d410004, 0x0022000400100800020102065280d600480,
    0x04100040410400010040800657809002100, 0x20001002040104008004051087812880020,
    0x0080208008020044010041109780a001001, 0x400804200080200040200810d7809100800,
    0x084008080020009010080002d780a004040, 0x100480001008800200802021287e0010004,
    0x800101002040100808001048087c4420200, 0x030002010000032004020048287e0008002,
    0x002200040010080002010209287c4200480, 0x000040108200400020100090d7802840018,
    0x20001002040104008004040928770080020, 0x800101002040100808001002d6809420200,
    0x00802080080200440100412128670001001, 0x04100040410400010040804c28784002100,
    0x03000201000003200402004654809408002, 0x40080420008020004020093120470900800,
    0x80010100204010080800113180072820200, 0x10048000100880020080213097002810004,
    0x08400808002000901008004e08384404040, 0x20001002040104008004044e4080d480020,
    0x00220004001008000201033183012a00480, 0x10048000101008234108570008008010004,
    0x0000401082004000201000ce40185440018, 0x041000404080201c8402a8c004020002100,
    0x030002010040101c0481a8a010080008002, 0x00004010800880233008560200202040018,
    0x08400808000200548242a88421000004040, 0x0022000401040021411c160800810200480,
    0x20001002040003180495888040100880020, 0x40080420020040223820560080040500800,
    0x04100040408020223862444004020002100, 0x8001010020200081419d120102004020200,
    0x03000201004010023a62602010080008002, 0x00802080080104048a62289000401001001,
    0x10048000101008049a62610008008010004, 0x0000401080088018059d800200202040018,
    0x4008042002004008459d100080040500800, 0x0022000401040000ba62440800810200480,
    0x2000100204000300ba62208040100880020, 0x0410004040802021459c104004020002100,
    0x80010100202000823a60460102004020200, 0x0840080800020041459d800421000004040,
    0x00802080080104084595881000401001001, 0x100480001010081c0585890008008010004,
    0x00004010800880149a42208200202040018, 0x03000201004010234198122010080008002,
    0x400804200200401c8a02288080040500800, 0x002200040104001c8405888800810200480,
    0x20001002040003236018160040100880020, 0x08400808000200633060460421000004040,
    0x00802080080104236020561000401001001, 0x800101002020009c8201a88102004020200,
    0x80001002051865880800100040100820200, 0x020020800a8488600402001000401008002,
    0x0081010022a488440100400102004001001, 0x00810100211a74040100400102004001001,
    0x0900020102a48a501008002010080004040, 0x00100040400a3580201000c004020040018,
    0x2040080802a58a008004040421000080020, 0x0000401080618a400201020200202200480,
    0x0404800010e582410040810008008002100, 0x40220004000275804020080800810100800,
    0x09000201011a70101008002010080004040, 0x8000100206e58a080800100040100820200,
    0x10080420001a55820080200080040410004, 0x4022000400e50a404020080800810100800,
    0x0010004042e50240201000c004020040018, 0x02002080091a75200402001000401008002,
    0x20400808011a60008004040421000080020, 0x00004010811a55800201020200202200480,
    0x1008042000e102420080200080040410004, 0x04048000101215810040810008008002100,
    0x080c6845300200440100402010080004040, 0x80245328c02000901008000040100820200,
    0x402013a8c60040002010008800810100800, 0x211280a8c40003200402000421000080020,
    0x10410417381008000201020080040410004, 0x04082847388020004020090008008002100,
    0x00a281a8c40104008004040102004001001, 0x082483a8c00200440100402010080004040,
    0x010083a8c40880020080204004020040018, 0x02080457384010080800101000401008002,
    0x042433a8408020004020090008008002100, 0x00400857390400010040800200202200480,
    0x110381a8841008000201020080040410004, 0x80084857302000901008000040100820200,
    0x20500457180003200402000421000080020, 0x00d30416180104008004040102004001001,
    0x00247b08410400010040800200202200480, 0x031384a0844010080800101000401008002,
    0x09538410180200440100402010080004040, 0x81538410842000901008000040100820200,
    0x055384800c8020004020090008008002100, 0x40087847220040002010008800810100800,
    0x202c7a40400003200402000421000080020, 0x000c7a41200880020080204004020040018,
    0x415304120e0040002010008800810100800, 0x01538088850400010040800200202200480,
    0x102c7b00201008000201020080040410004, 0x01510413180880020080204004020040018,
    0x022c7320404010080800101000401008002, 0x57000201000003101008000040100aa4018,
    0x00ac7844200104008004040102004001001, 0xa8c00808002000808004040102004152480,
    0xa8804010820040000201020080040558280, 0x560010020401040808001010004012a1808,
    0xa8900040410400002010008800810142422, 0x56010100204010040100402010080224015,
    0x288480001008800100408002002020583c0, 0x16002080080200600402000421000281948 ] : List ℕ).foldr (fun r t => r ||| (t <<< 140)) 0

private def row140 (i : ℕ) := Nat.land (Nat.shiftRight rows140 (Nat.mul 140 i)) (2^140 - 1)

def adj140 (x y : Fin 140) : Bool := (row140 x.val).testBit y.val

theorem g140_loopless : ∀ x, adj140 x x = false := by decide +kernel

theorem g140_symm : ∀ x y, adj140 x y = adj140 y x := by decide +kernel

/-- Adjacent vertices have disjoint neighborhoods. -/
private theorem disjoint140 : Checked (fun x =>
    scan (fun y => Nat.beq (Nat.land (row140 x) (row140 y)) 0) 140 (row140 x)) 140 :=
  start (by decide +kernel)

theorem g140_triangle_free (S : Finset (Fin 140)) (hs : S.card = 3) :
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj140 x y = true) := by
  intro h
  let v := S.orderEmbOfFin hs
  have edge (i j : Fin 3) (ij : i ≠ j) : (row140 (v i).val).testBit (v j).val :=
    h _ (S.orderEmbOfFin_mem hs i) _ (S.orderEmbOfFin_mem hs j) (v.injective.ne ij)
  have dis := scanned (disjoint140 _ (v 0).isLt) (edge 0 1 (by decide))
  exact emptyBits dis (both (edge 0 2 (by decide)) (edge 1 2 (by decide)))

/-- Each cyclic position has the same deleted vertices in both blocks. -/
private def deleted140 (r : Fin 3) (i : ℕ) : Bool :=
  let mask : ℕ :=
    if r = 0 then 0xd6000002580000000000057c01085200000
    else if r = 1 then 0x0100c2c8dc00001000006e8800000aa6000
    else 0x004a40002000003b0000000000004944000
  mask.testBit i

def del140 : Finset (Fin 3 × Fin 140) :=
  Finset.univ.filter fun p => deleted140 p.1 p.2.val

theorem g140_hitting_set_card : del140.card = 62 := by decide +kernel

theorem g140_survivors_card : (Pentagon.survivors del140).card = 716 := by
  rw [Pentagon.survivors_card, g140_hitting_set_card]

/-- Start with a neighbor a below d. Choose c between a and d adjacent to a,
then b between a and c adjacent to d. The last vertex must lie above d in
the common neighborhood of b and c. -/
private def pentagons140 (d : ℕ) : Bool :=
  scan (fun a =>
    scan (fun c =>
      scan (fun b =>
        scan (fun e => decide (∀ r : Fin 3,
          deleted140 r a ∨ deleted140 (r+1) b ∨ deleted140 (r+2) c ∨
          deleted140 r d ∨ deleted140 (r+1) e))
          140 (large (Nat.land (row140 b) (row140 c)) d))
        140 (large (small (row140 d) c) a))
      140 (large (small (row140 a) d) a))
    140 (small (row140 d) d)

private theorem checked140 : Checked pentagons140 140 := start (by decide +kernel)

/-- Every rotation is hit. This statement uses only the adjacency relation. -/
theorem g140_pentagon_hit (a b c d e : Fin 140)
    (bad : a < b ∧ b < c ∧ c < d ∧ d < e ∧
      adj140 a c ∧ adj140 a d ∧ adj140 b d ∧ adj140 b e ∧ adj140 c e) (r : Fin 3) :
    (r,a) ∈ del140 ∨ (r+1,b) ∈ del140 ∨ (r+2,c) ∈ del140 ∨
    (r,d) ∈ del140 ∨ (r+1,e) ∈ del140 := by
  obtain ⟨ab, bc, cd, de, ac, ad, bd, be, ce⟩ := bad
  have da := (g140_symm d a).trans ad
  have db := (g140_symm d b).trans bd
  unfold adj140 at da db ac be ce
  have ha := scanned (checked140 _ d.isLt) (smallBit (ab.trans (bc.trans cd)) da)
  have hc := scanned ha (largeBit (ab.trans bc) (smallBit cd ac))
  have hb := scanned hc (largeBit ab (smallBit bc db))
  have he := scanned hb (largeBit de (both be ce))
  simpa only [del140, Finset.mem_filter, Finset.mem_univ, true_and] using of_decide_eq_true he r

/-- The bound α(G140) < 23 was independently verified computationally.
It remains an explicit hypothesis for the lifts below. -/
def NoBlue140 : Prop :=
  ∀ T : Finset (Fin 140), T.card = 23 → ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → adj140 x y = false)

def G140 (h : NoBlue140) : CliqueGraph 140 3 23 where
  red := adj140
  loopless := g140_loopless
  symm := g140_symm
  noRed := g140_triangle_free
  noBlue := h

theorem r_5_26_ge_717_of_base (h : NoBlue140) : Nonempty (CliqueGraph 716 5 26) := by
  have lift := r_5_k_add_3_pentagon_deletion 140 23 (by decide +kernel) (G140 h) del140
    g140_pentagon_hit
  rw [g140_hitting_set_card] at lift
  exact lift

theorem r_3_3_26_ge_841_of_base (h : NoBlue140) : Nonempty (Color3Graph 840 3 3 26) :=
  r_3_s_m_add_3_six_copy 3 23 140 (by decide +kernel) ⟨G140 h⟩

theorem r_6_26_ge_841_of_base (h : NoBlue140) : Nonempty (CliqueGraph 840 6 26) :=
  r_6_k_add_3_six_copy 23 140 (by decide +kernel) ⟨G140 h⟩

theorem r_10_29_ge_3581_of_base (h : NoBlue140) : Nonempty (CliqueGraph 3580 10 29) :=
  (r_5_26_ge_717_of_base h).map (r_five_copy_odd_s (t := 2) (by decide +kernel))

theorem r_12_29_ge_4297_of_base (h : NoBlue140) : Nonempty (CliqueGraph 4296 12 29) :=
  (r_5_26_ge_717_of_base h).map (r_12_k_add_3_six_copy 716 26)

theorem r_3_5_29_ge_4297_of_base (h : NoBlue140) : Nonempty (Color3Graph 4296 3 5 29) :=
  (r_5_26_ge_717_of_base h).map (r_3_s_k_add_3_six_copy 716 5 26)

/-- Thirty-three unconditional lower bounds. Each graph has one vertex fewer
than the corresponding lower bound. The first two colors are interchanged
where necessary to put the triangle first. -/
theorem paper3_unconditional_master_summary :
    Nonempty (CliqueGraph 276 5 14) ∧
    Nonempty (Color3Graph 276 3 3 14) ∧
    Nonempty (CliqueGraph 312 5 15) ∧
    Nonempty (CliqueGraph 354 5 16) ∧
    Nonempty (Color3Graph 360 3 3 16) ∧
    Nonempty (CliqueGraph 426 5 18) ∧
    Nonempty (Color3Graph 438 3 3 18) ∧
    Nonempty (CliqueGraph 468 5 19) ∧
    Nonempty (Color3Graph 486 3 3 19) ∧
    Nonempty (CliqueGraph 735 7 17) ∧
    Nonempty (Color3Graph 882 3 4 17) ∧
    Nonempty (CliqueGraph 624 5 22) ∧
    Nonempty (Color3Graph 648 3 3 22) ∧
    Nonempty (CliqueGraph 648 6 22) ∧
    Nonempty (CliqueGraph 660 5 23) ∧
    Nonempty (Color3Graph 660 3 3 23) ∧
    Nonempty (CliqueGraph 660 6 23) ∧
    Nonempty (CliqueGraph 1260 7 22) ∧
    Nonempty (Color3Graph 1512 3 4 22) ∧
    Nonempty (CliqueGraph 1260 8 22) ∧
    Nonempty (CliqueGraph 1512 9 22) ∧
    Nonempty (CliqueGraph 1255 7 23) ∧
    Nonempty (Color3Graph 1506 3 4 23) ∧
    Nonempty (CliqueGraph 1255 8 23) ∧
    Nonempty (CliqueGraph 1506 9 23) ∧
    Nonempty (CliqueGraph 3300 10 26) ∧
    Nonempty (CliqueGraph 3960 12 26) ∧
    Nonempty (Color3Graph 3960 3 5 26) ∧
    Nonempty (CliqueGraph 6300 15 25) ∧
    Nonempty (CliqueGraph 7560 18 25) ∧
    Nonempty (Color3Graph 7560 3 7 25) ∧
    Nonempty (MultiColorGraph 3960 [3, 3, 3] 26) ∧
    Nonempty (MultiColorGraph 9072 [3, 3, 4] 25) :=
  ⟨r_5_14_ge_277, r_3_3_14_ge_277, r_5_15_ge_313, r_5_16_ge_355, r_3_3_16_ge_361,
    r_5_18_ge_427, r_3_3_18_ge_439, r_5_19_ge_469, r_3_3_19_ge_487, r_7_17_ge_736,
    r_3_4_17_ge_883.map swapFirst, r_5_22_ge_625, r_3_3_22_ge_649, r_6_22_ge_649,
    r_5_23_ge_661, r_3_3_23_ge_661, r_6_23_ge_661, r_7_22_ge_1261,
    r_3_4_22_ge_1513.map swapFirst, r_8_22_ge_1261, r_9_22_ge_1513, r_7_23_ge_1256,
    r_3_4_23_ge_1507.map swapFirst, r_8_23_ge_1256, r_9_23_ge_1507, r_10_26_ge_3301,
    r_12_26_ge_3961, r_3_5_26_ge_3961, r_15_25_ge_6301, r_18_25_ge_7561, r_3_7_25_ge_7561,
    r_3_3_3_26_ge_3961, r_3_3_4_25_ge_9073⟩

/-- Fourteen further bounds from the respective independence bounds on
the ordered graphs of orders 140, 258 and 266. -/
theorem paper3_conditional_master_summary (h140 : NoBlue140)
    (h258 : ∀ T : Finset (Fin 258), T.card = 20 →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red258 x y = false))
    (h266 : ∀ T : Finset (Fin 266), T.card = 21 →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red266 x y = false)) :
    Nonempty (CliqueGraph 716 5 26) ∧
    Nonempty (Color3Graph 840 3 3 26) ∧
    Nonempty (CliqueGraph 840 6 26) ∧
    Nonempty (CliqueGraph 3580 10 29) ∧
    Nonempty (CliqueGraph 4296 12 29) ∧
    Nonempty (Color3Graph 4296 3 5 29) ∧
    Nonempty (CliqueGraph 1290 7 23) ∧
    Nonempty (CliqueGraph 1290 8 23) ∧
    Nonempty (Color3Graph 1548 3 4 23) ∧
    Nonempty (CliqueGraph 1548 9 23) ∧
    Nonempty (CliqueGraph 1330 7 24) ∧
    Nonempty (CliqueGraph 1330 8 24) ∧
    Nonempty (Color3Graph 1596 3 4 24) ∧
    Nonempty (CliqueGraph 1596 9 24) :=
  ⟨r_5_26_ge_717_of_base h140, r_3_3_26_ge_841_of_base h140, r_6_26_ge_841_of_base h140,
    r_10_29_ge_3581_of_base h140, r_12_29_ge_4297_of_base h140,
    r_3_5_29_ge_4297_of_base h140, r_7_23_ge_1291_of_base h258, r_8_23_ge_1291_of_base h258,
    r_3_4_23_ge_1549_of_base h258, r_9_23_ge_1549_of_base h258, r_7_24_ge_1331_of_base h266,
    r_8_24_ge_1331_of_base h266, r_3_4_24_ge_1597_of_base h266, r_9_24_ge_1597_of_base h266⟩
