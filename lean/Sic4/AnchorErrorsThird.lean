import Sic4.AnchorErrorsOrder
import Mathlib.Tactic.FinCases

/-!
# A determinant from the three-anchor certificate

This is record 3 in the input file rank_rows.bin, with rows and columns
01234 and base graph 0000200020020002000000200. Graph identifiers start
at one. The reduction nodes share common subproofs up to relabelling and
reversal. All edge permutations are checked in the kernel.
-/

namespace Sic4.Anchor.Elim.Third
open Graph

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def dictionary : ℕ → Stored
  | 1 => ⟨3,(arcs 3 0xa28a041050410 9)⟩
  | 5 => ⟨4,(arcs 4 0x2cb2c2082451458618 12)⟩
  | 9 => ⟨5,(arcs 5 0x145140c30ca28a659660820 15)⟩
  | 14 => ⟨5,(arcs 5 0xc1048cb2e2882451458618 15)⟩
  | 15 => ⟨5,(arcs 5 0x1430c8d34ca082659060818 15)⟩
  | 16 => ⟨5,(arcs 5 0x1c70c4cb2e2082451060818 15)⟩
  | _ => ⟨0,[]⟩

private theorem g0 : Tree dictionary (arcs 4 0xc369a451208 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g1 : Tree dictionary (arcs 5 0x1048e369a451208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (0 : Fin 5)).symm (Tree.two (E := (arcs 4 0x69a451208 6)) 3 0 3 0
      (Tree.act g0 (movement 4 0) false (by decide +kernel))
      (Tree.act g0 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g2 : Tree dictionary (arcs 5 0x41238da691448200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x1048e369a451208 10)) 0 (Tree.act g1 (movement 5 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g3 : Tree dictionary (arcs 5 0x1048e369a451248200 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x41238da691449208 11)) 0 (Tree.act g2 (movement 5 28) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g4 : Tree dictionary (arcs 5 0x41238da692451248200 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x1048e369a491449208 12)) 0 (Tree.act g3 (movement 5 49) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g5 : Tree dictionary (arcs 5 0x1048e36da692451248200 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x41238db69a491449208 13)) 0 (Tree.act g4 (movement 5 78) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g6 : Tree dictionary (arcs 5 0x241048e36da692451248200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x9041238db69a491449208 14)) 0 (Tree.act g5 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g7 : Tree dictionary (arcs 4 0x82451208 6) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g8 : Tree dictionary (arcs 3 0x82451208 6) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g9 : Tree dictionary (arcs 4 0xc369a041410208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0xc369a410 6).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 2
      (Tree.act g7 ((movement 4 3).trans (finSuccEquiv' (1 : Fin 4))) false (by decide +kernel))
      (Tree.act g8 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g10 : Tree dictionary (arcs 5 0x1048e369a091450208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1048e369a451208 10).map (Prod.map (finSuccEquiv' (2 : Fin 5)) (finSuccEquiv' (2 : Fin 5))))) 0 1
      (Tree.act g1 ((movement 5 0).trans (finSuccEquiv' (2 : Fin 5))) false (by decide +kernel))
      (Tree.act g9 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g11 : Tree dictionary (arcs 5 0x1c70b0c38a2651448200 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x71c2c30e2899451208 12)) 0 (Tree.act g10 (movement 5 27) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g12 : Tree dictionary (arcs 5 0x1048e32da692651448200 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x41238cb69a499451208 13)) 0 (Tree.act g11 (movement 5 48) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g13 : Tree dictionary (arcs 5 0x141048e36e269a451248200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x5041238db89a691449208 14)) 0 (Tree.act g12 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g14 : Tree dictionary (arcs 3 0x2082451448208 9) [(1,1)] :=
  Tree.act (Tree.leaf 1) (movement 3 0) true (by decide +kernel)

private theorem g15 : Tree dictionary (arcs 4 0x30da682451448208 11) [(1,8)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (3 : Fin 4)).symm (Tree.two (E := (arcs 3 0x2451448208 7)) 2 0 2 0
      (Tree.act g14 (movement 3 0) false (by decide +kernel))
      (Tree.act g14 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g16 : Tree dictionary (arcs 5 0x41238c369a651448208 13) [(1,64)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 5)).symm (Tree.two (E := (arcs 4 0x30da682448208 9)) 1 2 1 2
      (Tree.act g15 (movement 4 0) false (by decide +kernel))
      (Tree.act g15 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g17 : Tree dictionary (arcs 5 0x3041238e269a451448200 14) [(1,320)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0xc1048e389a691451208 13)) 0 (Tree.act g16 (movement 5 49) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g18 : Tree dictionary (arcs 5 0xc1048e36e269a451448200 15) [(1,320)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x3041238db89a691451208 14)) 0 (Tree.act g17 (movement 5 78) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g19 : Tree dictionary (arcs 4 0x30da691448200 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xc369a451208 8)) 0 (Tree.act g0 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g20 : Tree dictionary (arcs 4 0xc369a451208000 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x30da691448200 9)) 0 (Tree.act g19 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g21 : Tree dictionary (arcs 5 0x1048e369a451048208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1048e369a451208 10).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g1 ((movement 5 0).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g20 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g22 : Tree dictionary (arcs 5 0x41238da68a451448200 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x1048e369a291451208 12)) 0 (Tree.act g21 (movement 5 49) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g23 : Tree dictionary (arcs 5 0x1048e34da69a451248200 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x41238d369a691449208 13)) 0 (Tree.act g22 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g24 : Tree dictionary (arcs 5 0x1c1048e38da692451248200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x7041238e369a491449208 14)) 0 (Tree.act g23 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g25 : Tree dictionary (arcs 4 0x3682451208 7) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g26 : Tree dictionary (arcs 3 0x2091448200 7) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g27 : Tree dictionary (arcs 4 0x30da691050208 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0x30da691408 7).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 1
      (Tree.act g25 ((movement 4 4).trans (finSuccEquiv' (1 : Fin 4))) true (by decide +kernel))
      (Tree.act g26 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g28 : Tree dictionary (arcs 5 0x41130e2899650208 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.two (E := (arcs 4 0x30ca099648 7)) 0 2 0 2
      (Tree.act g27 (movement 4 2) false (by decide +kernel))
      (Tree.act g27 (movement 4 2) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g29 : Tree dictionary (arcs 3 0x82041410208 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g30 : Tree dictionary (arcs 4 0xc369a091450208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0xc369a451208 8).map (Prod.map (finSuccEquiv' (2 : Fin 4)) (finSuccEquiv' (2 : Fin 4))))) 0 1
      (Tree.act g0 ((movement 4 0).trans (finSuccEquiv' (2 : Fin 4))) false (by decide +kernel))
      (Tree.act g29 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g31 : Tree dictionary (arcs 4 0x30da682451408200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xc369a091450208 10)) 0 (Tree.act g30 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g32 : Tree dictionary (arcs 5 0x41134e288a659050208 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x41134e288a659408 11).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g28 ((movement 5 60).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g31 (movement 4 2) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g33 : Tree dictionary (arcs 5 0x71c4c30e288a651448200 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x1c7130c38a2299451208 13)) 0 (Tree.act g32 (movement 5 50) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g34 : Tree dictionary (arcs 5 0x2471c4c30e288a651448200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x91c7130c38a2299451208 14)) 0 (Tree.act g33 (movement 5 102) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g35 : Tree dictionary (arcs 4 0xb0c369a651448200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x2c30da699451208 10)) 0 (Tree.act g30 (movement 4 7) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g36 : Tree dictionary (arcs 4 0x2c30da699451208000 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xb0c369a651448200 11)) 0 (Tree.act g35 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g37 : Tree dictionary (arcs 5 0x5041238e269a451048208 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x5041238e269a451208 12).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g10 ((movement 5 65).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g36 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g38 : Tree dictionary (arcs 5 0x1c7142c30e28a2651448200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x71c50b0c38a2899451208 14)) 0 (Tree.act g37 (movement 5 103) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g39 : Tree dictionary (arcs 5 0x48c369a451208 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.one (E := (arcs 4 0x369a451208 7)) 3 0
      (Tree.act g0 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g40 : Tree dictionary (arcs 5 0x41238da691050208 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x41238da691408 9).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g39 ((movement 5 20).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g19 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g41 : Tree dictionary (arcs 3 0x82451208000 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g42 : Tree dictionary (arcs 4 0xc369a451048208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0xc369a451208 8).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 1
      (Tree.act g0 ((movement 4 0).trans (finSuccEquiv' (1 : Fin 4))) false (by decide +kernel))
      (Tree.act g41 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g43 : Tree dictionary (arcs 4 0x30da691441208200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xc369a451048208 10)) 0 (Tree.act g42 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g44 : Tree dictionary (arcs 5 0x41238da68a451050208 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x41238da68a451408 11).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g40 ((movement 5 49).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g43 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g45 : Tree dictionary (arcs 5 0x1048e34da68a651448200 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x41238d369a299451208 13)) 0 (Tree.act g44 (movement 5 78) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g46 : Tree dictionary (arcs 5 0x1c1048e34e269a451248200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x7041238d389a691449208 14)) 0 (Tree.act g45 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g47 : Tree dictionary (arcs 3 0x82451048208 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g48 : Tree dictionary (arcs 4 0xc3682651448208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 4)).symm (Tree.two (E := (arcs 3 0x82448208 6)) 1 0 1 2
      (Tree.act g47 (movement 3 0) false (by decide +kernel))
      (Tree.act g47 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g49 : Tree dictionary (arcs 5 0x1048c389a691450208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.two (E := (arcs 4 0xc3682651448 8)) 0 1 0 1
      (Tree.act g48 (movement 4 0) false (by decide +kernel))
      (Tree.act g48 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g50 : Tree dictionary (arcs 4 0xc30da699451208200 12) [(1,40)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x30c369a651448208 11)) 0 (Tree.act g15 (movement 4 7) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g51 : Tree dictionary (arcs 5 0x3041238e269a451050208 14) [(1,160)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x3041238e269a451408 12).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g49 ((movement 5 65).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g50 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g52 : Tree dictionary (arcs 5 0xc1048e34e269a651448200 15) [(1,160)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x3041238d389a699451208 14)) 0 (Tree.act g51 (movement 5 78) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g53 : Tree dictionary (arcs 5 0x123682451208 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g54 : Tree dictionary (arcs 4 0xda091448200 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g55 : Tree dictionary (arcs 5 0x1044e2899050208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1044e2899408 8).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g53 ((movement 5 18).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g54 (movement 4 5) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g56 : Tree dictionary (arcs 4 0x4c369a091448200 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x130da682451208 9)) 0 (Tree.act g27 (movement 4 16) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g57 : Tree dictionary (arcs 5 0x1044d38a2699050208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1044d38a2699408 10).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g55 ((movement 5 60).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g56 (movement 4 5) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g58 : Tree dictionary (arcs 3 0x2091441208200 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 3 0x82451048208 8)) 0 (Tree.act g47 (movement 3 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g59 : Tree dictionary (arcs 4 0x30da68a451050208 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0x30da68a451408 9).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 1
      (Tree.act g27 ((movement 4 12).trans (finSuccEquiv' (1 : Fin 4))) true (by decide +kernel))
      (Tree.act g58 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g60 : Tree dictionary (arcs 4 0x4d3282099641408200 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x134ca082659050208 11)) 0 (Tree.act g59 (movement 4 6) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g61 : Tree dictionary (arcs 5 0x5148e32da082659050208 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x5148e32da082659408 12).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g57 ((movement 5 56).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g60 (movement 4 0) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g62 : Tree dictionary (arcs 5 0x1c7148c30e288a651448200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x71c5230c38a2299451208 14)) 0 (Tree.act g61 (movement 5 70) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g63 : Tree dictionary (arcs 5 0x41238da682451448208 13) [(1,64)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (3 : Fin 5)).symm (Tree.two (E := (arcs 4 0x30c2451448208 9)) 2 3 2 3
      (Tree.act g15 (movement 4 0) false (by decide +kernel))
      (Tree.act g15 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g64 : Tree dictionary (arcs 5 0x1048e32da69a451448200 14) [(1,320)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x41238cb69a691451208 13)) 0 (Tree.act g63 (movement 5 78) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g65 : Tree dictionary (arcs 5 0x141048e38da69a451248200 15) [(1,320)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x5041238e369a691449208 14)) 0 (Tree.act g64 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g66 : Tree dictionary (arcs 4 0xc30da69a451448208 12) [(5,1)] :=
  Tree.act (Tree.leaf 5) (movement 4 2) true (by decide +kernel)

private theorem g67 : Tree dictionary (arcs 5 0x1048e30da69a451448208 14) [(5,8)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.two (E := (arcs 4 0xda69a451448208 10)) 3 0 3 0
      (Tree.act g66 (movement 4 0) false (by decide +kernel))
      (Tree.act g66 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g68 : Tree dictionary (arcs 5 0xc1048e38da69a451448200 15) [(5,8)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x3041238e369a691451208 14)) 0 (Tree.act g67 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g69 : Tree dictionary (arcs 4 0x30da68a451448200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xc369a291451208 10)) 0 (Tree.act g42 (movement 4 12) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g70 : Tree dictionary (arcs 4 0xc369a291451208000 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x30da68a451448200 11)) 0 (Tree.act g69 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g71 : Tree dictionary (arcs 5 0x1048e34da69a451048208 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1048e34da69a451208 12).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g21 ((movement 5 78).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g70 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g72 : Tree dictionary (arcs 5 0x1c1048e38da68a451448200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x7041238e369a291451208 14)) 0 (Tree.act g71 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g73 : Tree dictionary (arcs 5 0x1048e3682651448208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 5)).symm (Tree.two (E := (arcs 4 0xc369a448208 8)) 1 0 1 2
      (Tree.act g42 (movement 4 0) false (by decide +kernel))
      (Tree.act g42 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g74 : Tree dictionary (arcs 4 0xc369a091451208200 12) [(1,40)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x30da682451448208 11)) 0 (Tree.act g15 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g75 : Tree dictionary (arcs 5 0x1048e34da682651448208 14) [(1,160)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (3 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1048e3682651448208 12).map (Prod.map (finSuccEquiv' (3 : Fin 5)) (finSuccEquiv' (3 : Fin 5))))) 2 1
      (Tree.act g73 ((movement 5 0).trans (finSuccEquiv' (3 : Fin 5))) false (by decide +kernel))
      (Tree.act g74 (movement 4 12) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g76 : Tree dictionary (arcs 5 0x1c1048e32e269a451448200 15) [(1,160)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x7041238cb89a691451208 14)) 0 (Tree.act g75 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g77 : Tree dictionary (arcs 4 0xc3099650208 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g78 : Tree dictionary (arcs 4 0xc369a291041410208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0xc369a291410 8).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 2
      (Tree.act g77 ((movement 4 14).trans (finSuccEquiv' (1 : Fin 4))) true (by decide +kernel))
      (Tree.act g47 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g79 : Tree dictionary (arcs 5 0x1048e32da682651450208 14) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1048e32da699451208 12).map (Prod.map (finSuccEquiv' (2 : Fin 5)) (finSuccEquiv' (2 : Fin 5))))) 0 1
      (Tree.act g10 ((movement 5 78).trans (finSuccEquiv' (2 : Fin 5))) true (by decide +kernel))
      (Tree.act g78 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g80 : Tree dictionary (arcs 5 0x141048e32e269a651448200 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x5041238cb89a699451208 14)) 0 (Tree.act g79 (movement 5 33) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g81 : Tree dictionary (arcs 3 0x82091451208200 10) [(1,5)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 3 0x2082451448208 9)) 0 (Tree.act g14 (movement 3 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g82 : Tree dictionary (arcs 4 0x4c30da682651448208 12) [(1,20)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (3 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0xc3682651448208 10).map (Prod.map (finSuccEquiv' (3 : Fin 4)) (finSuccEquiv' (3 : Fin 4))))) 2 1
      (Tree.act g48 ((movement 4 0).trans (finSuccEquiv' (3 : Fin 4))) false (by decide +kernel))
      (Tree.act g81 (movement 3 5) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g83 : Tree dictionary (arcs 5 0x71c4c30e2882651448208 14) [(1,160)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.two (E := (arcs 4 0x4c30c2651448208 10)) 2 3 2 3
      (Tree.act g82 (movement 4 0) false (by decide +kernel))
      (Tree.act g82 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g84 : Tree dictionary (arcs 5 0x1c70c4c30e28a2651448200 15) [(1,160)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 5 0x71c3130c38a2899451208 14)) 0 (Tree.act g83 (movement 5 102) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g85 : Tree dictionary (arcs 4 0x3082651448208 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (3 : Fin 4)).symm (Tree.one (E := (arcs 3 0x2091448208 7)) 1 0
      (Tree.act g47 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g86 : Tree dictionary (arcs 4 0x134c369a082651448208 13) [(1,24)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (3 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0x3082651448208 9).map (Prod.map (finSuccEquiv' (3 : Fin 4)) (finSuccEquiv' (3 : Fin 4))))) 2 2
      (Tree.act g85 ((movement 4 0).trans (finSuccEquiv' (3 : Fin 4))) false (by decide +kernel))
      (Tree.act g14 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g87 : Tree dictionary (arcs 5 0x141048e30e269a651448208 15) [(1,160)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x41238c369a651448208 13).map (Prod.map (finSuccEquiv' (4 : Fin 5)) (finSuccEquiv' (4 : Fin 5))))) 2 1
      (Tree.act g16 ((movement 5 0).trans (finSuccEquiv' (4 : Fin 5))) false (by decide +kernel))
      (Tree.act g86 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g88 : Tree dictionary (arcs 3 0x2091050208 7) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g89 : Tree dictionary (arcs 4 0x30da299041410208 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0x30da299410 7).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 2
      (Tree.act g25 ((movement 4 15).trans (finSuccEquiv' (1 : Fin 4))) true (by decide +kernel))
      (Tree.act g88 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g90 : Tree dictionary (arcs 5 0x1c3030e2882651450208 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c3030e2899451208 11).map (Prod.map (finSuccEquiv' (2 : Fin 5)) (finSuccEquiv' (2 : Fin 5))))) 0 1
      (Tree.act g28 ((movement 5 28).trans (finSuccEquiv' (2 : Fin 5))) true (by decide +kernel))
      (Tree.act g89 (movement 4 0) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g91 : Tree dictionary (arcs 3 0x81050208 6) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g92 : Tree dictionary (arcs 2 0x41048208 6) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g93 : Tree dictionary (arcs 3 0x282091041410208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 3)).symm (Tree.pair (E := ((arcs 3 0x282091410 6).map (Prod.map (finSuccEquiv' (1 : Fin 3)) (finSuccEquiv' (1 : Fin 3))))) 0 2
      (Tree.act g91 ((movement 3 5).trans (finSuccEquiv' (1 : Fin 3))) false (by decide +kernel))
      (Tree.act g92 (movement 2 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g94 : Tree dictionary (arcs 4 0x2c30da682651450208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (2 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0x2c30da699451208 10).map (Prod.map (finSuccEquiv' (2 : Fin 4)) (finSuccEquiv' (2 : Fin 4))))) 0 1
      (Tree.act g30 ((movement 4 7).trans (finSuccEquiv' (2 : Fin 4))) true (by decide +kernel))
      (Tree.act g93 (movement 3 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g95 : Tree dictionary (arcs 4 0xb0c369a099451408200 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x2c30da682651450208 12)) 0 (Tree.act g94 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g96 : Tree dictionary (arcs 5 0x1c1048d34e288a659050208 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c1048d34e288a659408 13).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g90 ((movement 5 105).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g95 (movement 4 2) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g97 : Tree dictionary (arcs 5 0x1c1030e2899450208 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.two (E := (arcs 4 0x130c2099648 7)) 0 1 0 2
      (Tree.act g27 (movement 4 3) true (by decide +kernel))
      (Tree.act g27 (movement 4 3) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g98 : Tree dictionary (arcs 4 0x30da099451208200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xc3682651448208 10)) 0 (Tree.act g48 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g99 : Tree dictionary (arcs 5 0x41232e269a451050208 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x41232e269a451408 11).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g97 ((movement 5 48).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g98 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g100 : Tree dictionary (arcs 4 0x130c369a099451208200 13) [(1,20)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x4c30da682651448208 12)) 0 (Tree.act g82 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g101 : Tree dictionary (arcs 5 0x1c1048e32e269a451050208 15) [(1,80)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c1048e32e269a451408 13).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g99 ((movement 5 108).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g100 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g102 : Tree dictionary (arcs 5 0x1c0c3882651448208 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.one (E := (arcs 4 0x30c2651448208 9)) 2 3
      (Tree.act g48 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g103 : Tree dictionary (arcs 4 0xb0da682451448200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x2c369a091451208 10)) 0 (Tree.act g48 (movement 4 12) true (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g104 : Tree dictionary (arcs 5 0x1c5030e2882651448208 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c0c3882651448208 11).map (Prod.map (finSuccEquiv' (4 : Fin 5)) (finSuccEquiv' (4 : Fin 5))))) 2 1
      (Tree.act g102 ((movement 5 0).trans (finSuccEquiv' (4 : Fin 5))) false (by decide +kernel))
      (Tree.act g103 (movement 4 12) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g105 : Tree dictionary (arcs 4 0xb0c369a691441408200 13) [(1,20)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x2c30da69a451050208 12)) 0 (Tree.act g82 (movement 4 16) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g106 : Tree dictionary (arcs 5 0x1c7148c30e2882651448208 15) [(1,80)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c7230c3882651448208 13).map (Prod.map (finSuccEquiv' (4 : Fin 5)) (finSuccEquiv' (4 : Fin 5))))) 2 1
      (Tree.act g104 ((movement 5 26).trans (finSuccEquiv' (4 : Fin 5))) true (by decide +kernel))
      (Tree.act g105 (movement 4 16) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g107 : Tree dictionary (arcs 5 0x141048e38da682651448208 15) [(14,1)] :=
  Tree.act (Tree.leaf 14) (movement 5 45) true (by decide +kernel)

private theorem g108 : Tree dictionary (arcs 4 0x2c30da69a451448200 12) [(1,40)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xb0c369a691451208 11)) 0 (Tree.act g15 (movement 4 9) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g109 : Tree dictionary (arcs 4 0xb0c369a691451208000 13) [(1,40)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x2c30da69a451448200 12)) 0 (Tree.act g108 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g110 : Tree dictionary (arcs 5 0x141048e38da69a451048208 15) [(1,224)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x141048e38da69a451208 13).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g63 ((movement 5 65).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g109 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g111 : Tree dictionary (arcs 5 0x1c1044d30e288a859650208 15) [(15,1)] :=
  Tree.act (Tree.leaf 15) (movement 5 6) true (by decide +kernel)

private theorem g112 : Tree dictionary (arcs 5 0xc1048e30e269a651450208 15) [(16,1)] :=
  Tree.act (Tree.leaf 16) (movement 5 6) true (by decide +kernel)

private theorem g113 : Tree dictionary (arcs 5 0x41230e269a451448208 13) [(1,64)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (3 : Fin 5)).symm (Tree.two (E := (arcs 4 0x30da451448208 9)) 2 0 2 3
      (Tree.act g15 (movement 4 0) false (by decide +kernel))
      (Tree.act g15 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g114 : Tree dictionary (arcs 4 0x30c369a691451208200 13) [(5,1)] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0xc30da69a451448208 12)) 0 (Tree.act g66 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g115 : Tree dictionary (arcs 5 0x1c1048e30e269a451448208 15) [(1,64),(5,4)] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (4 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x41230e269a451448208 13).map (Prod.map (finSuccEquiv' (4 : Fin 5)) (finSuccEquiv' (4 : Fin 5))))) 3 1
      (Tree.act g113 ((movement 5 0).trans (finSuccEquiv' (4 : Fin 5))) false (by decide +kernel))
      (Tree.act g114 (movement 4 23) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g116 : Tree dictionary (arcs 4 0x4c30da68a651448200 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x130c369a299451208 11)) 0 (Tree.act g59 (movement 4 9) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g117 : Tree dictionary (arcs 4 0x130c369a299451208000 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x4c30da68a651448200 12)) 0 (Tree.act g116 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g118 : Tree dictionary (arcs 5 0x1c1048e34e269a451048208 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c1048e34e269a451208 13).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g44 ((movement 5 65).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g117 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g119 : Tree dictionary (arcs 5 0x48da441208 7) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g120 : Tree dictionary (arcs 4 0x368a451200 7) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g121 : Tree dictionary (arcs 5 0x48d369a441208 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x48d369a448 7).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g119 ((movement 5 78).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g120 (movement 4 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g122 : Tree dictionary (arcs 4 0x4c369a441208 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g123 : Tree dictionary (arcs 4 0x130da691048200 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x4c369a441208 8)) 0 (Tree.act g122 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g124 : Tree dictionary (arcs 5 0x1c5238c2099050208 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c5238c2099408 9).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g121 ((movement 5 10).trans (finSuccEquiv' (1 : Fin 5))) true (by decide +kernel))
      (Tree.act g123 (movement 4 1) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g125 : Tree dictionary (arcs 3 0x82441408200 8) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g126 : Tree dictionary (arcs 4 0x4cb082659050208 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0x4cb082659408 8).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 1
      (Tree.act g122 ((movement 4 3).trans (finSuccEquiv' (1 : Fin 4))) true (by decide +kernel))
      (Tree.act g125 (movement 3 0) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g127 : Tree dictionary (arcs 4 0x132c2099641408200 11) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x4cb082659050208 10)) 0 (Tree.act g126 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g128 : Tree dictionary (arcs 5 0x145232e2082659050208 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x145232e2082659408 11).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g124 ((movement 5 59).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g127 (movement 4 0) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g129 : Tree dictionary (arcs 2 0x1041208200 7) [] :=
  Tree.short (by unfold Balanced; decide +kernel) (by decide +kernel)

private theorem g130 : Tree dictionary (arcs 3 0xa082451050208 9) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 3)).symm (Tree.pair (E := ((arcs 3 0xa082451408 7).map (Prod.map (finSuccEquiv' (1 : Fin 3)) (finSuccEquiv' (1 : Fin 3))))) 0 1
      (Tree.act g88 ((movement 3 5).trans (finSuccEquiv' (1 : Fin 3))) false (by decide +kernel))
      (Tree.act g129 (movement 2 0) false (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g131 : Tree dictionary (arcs 3 0x282091441408200 10) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 3 0xa082451050208 9)) 0 (Tree.act g130 (movement 3 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g132 : Tree dictionary (arcs 4 0x4d32da082659050208 12) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 4)).symm (Tree.pair (E := ((arcs 4 0x4d32da082659408 10).map (Prod.map (finSuccEquiv' (1 : Fin 4)) (finSuccEquiv' (1 : Fin 4))))) 0 1
      (Tree.act g126 ((movement 4 16).trans (finSuccEquiv' (1 : Fin 4))) true (by decide +kernel))
      (Tree.act g131 (movement 3 0) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g133 : Tree dictionary (arcs 4 0x134cb682099641408200 13) [] :=
  Tree.collect (Tree.reorder
    (Tree.loop (E := (arcs 4 0x4d32da082659050208 12)) 0 (Tree.act g132 (movement 4 0) false (by decide +kernel)))
    (by decide +kernel)) (by decide +kernel)

private theorem g134 : Tree dictionary (arcs 5 0x1c5148e32e2082659050208 15) [] :=
  Tree.collect (Tree.reorder
    (Tree.relabel (finSuccEquiv' (1 : Fin 5)).symm (Tree.pair (E := ((arcs 5 0x1c5148e32e2082659408 13).map (Prod.map (finSuccEquiv' (1 : Fin 5)) (finSuccEquiv' (1 : Fin 5))))) 0 1
      (Tree.act g128 ((movement 5 105).trans (finSuccEquiv' (1 : Fin 5))) false (by decide +kernel))
      (Tree.act g133 (movement 4 0) true (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

private theorem g135 : Tree dictionary (arcs 5 0x41048e38da69a451448208 15) [(9,1)] :=
  Tree.act (Tree.leaf 9) (movement 5 8) true (by decide +kernel)

/-- Representatives of the 120 terms up to relabelling and reversal. -/
private def patterns (k : Fin 27) : Arcs (Fin 5) :=
  arcs 5 (([
    0x241048e36da692451248200,
    0x141048e36e269a451248200,
    0xc1048e36e269a451448200,
    0x1c1048e38da692451248200,
    0x2471c4c30e288a651448200,
    0x1c7142c30e28a2651448200,
    0x1c1048e34e269a451248200,
    0xc1048e34e269a651448200,
    0x1c7148c30e288a651448200,
    0x141048e38da69a451248200,
    0xc1048e38da69a451448200,
    0x1c1048e38da68a451448200,
    0x1c1048e32e269a451448200,
    0x141048e32e269a651448200,
    0x1c70c4c30e28a2651448200,
    0x141048e30e269a651448208,
    0x1c1048d34e288a659050208,
    0x1c1048e32e269a451050208,
    0x1c7148c30e2882651448208,
    0x141048e38da682651448208,
    0x141048e38da69a451048208,
    0x1c1044d30e288a859650208,
    0xc1048e30e269a651450208,
    0x1c1048e30e269a451448208,
    0x1c1048e34e269a451048208,
    0x1c5148e32e2082659050208,
    0x41048e38da69a451448208] : List ℕ).getD k.val 0) 15

private def evaluations (k : Fin 27) : Sparse ℕ :=
  ([
    [],
    [],
    [(1,320)],
    [],
    [],
    [],
    [],
    [(1,160)],
    [],
    [(1,320)],
    [(5,8)],
    [],
    [(1,160)],
    [],
    [(1,160)],
    [(1,160)],
    [],
    [(1,80)],
    [(1,80)],
    [(14,1)],
    [(1,224)],
    [(15,1)],
    [(16,1)],
    [(1,64),(5,4)],
    [],
    [],
    [(9,1)]] : List (Sparse ℕ)).getD k.val []

private theorem pattern_sound (k : Fin 27) : Tree dictionary (patterns k) (evaluations k) := by
  fin_cases k
  · exact g6
  · exact g13
  · exact g18
  · exact g24
  · exact g34
  · exact g38
  · exact g46
  · exact g52
  · exact g62
  · exact g65
  · exact g68
  · exact g72
  · exact g76
  · exact g80
  · exact g84
  · exact g87
  · exact g96
  · exact g101
  · exact g106
  · exact g107
  · exact g110
  · exact g111
  · exact g112
  · exact g115
  · exact g118
  · exact g134
  · exact g135

/-- Each 13-bit entry consists of a 5-bit pattern number, a 7-bit
permutation number, and an orientation bit. -/
private def pick (i : Fin 120) : ℕ :=
  (0xf59aca84ee26fc262c884e64f48ed09d309584b1292cb3d6e278a3a2cac99c4e927513168d2643a2947530e5190c3461963a3858a3bb33308f84690cc761663e88a3c7aac9904eba367a128cd463599e4b04e31cf2882cb63ae4f832bfaa89dfe85278ac9e3adea7a37e4889d84e6273fa889da4e117aac3a3a62f0c372c109a5854279fa38c998498f92c23d63eac9f86413120b05c27fab709b8418f747244d91cd8f247063991cb8e509a63842638f4471a38e2668f2fa8c4891c313109868c31c0 >>> (13*i.val)) % 8192

private def ix (i : Fin 120) : Fin 27 := Fin.ofNat 27 (pick i % 32)

private def perm (i : Fin 120) : Perm5 := movement 5 ((pick i / 32) % 128)

private def rev (i : Fin 120) : Bool := decide (4096 ≤ pick i)

private def terms (i : Fin 120) : Sparse ℕ := evaluations (ix i)

def base : Stored := ⟨5,(arcs 5 0x5140c328a659820 10)⟩

private theorem coincide : ∀ i : Fin 120,
    (act (perm i) (rev i) (patterns (ix i))).Perm
      ((show Arcs (Fin 5) from base.edges) ++ columnMinor id id (order5 i)) := by
  decide +kernel

def row : Sparse ℕ := [(1,-800),(5,-20),(9,1),(14,5),(15,1),(16,1)]

def witness : Minor dictionary order5 row where
  base := base
  u := id
  v := id
  terms := terms
  reduced i := Tree.act (pattern_sound (ix i)) (perm i) (rev i) (coincide i)
  check := Radix.minor_sound 16 order5 terms (parity 5) (fun i => Radix.quick 16 (terms i))
    order5_sign (fun i => Radix.quick_eq _ _) (Radix.quick_eq 16 row) (by decide +kernel)

theorem identity (S : SIC) : value (moments dictionary S) row = 0 := witness.vanish S

end Sic4.Anchor.Elim.Third
