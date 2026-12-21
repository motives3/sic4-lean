import Sic4.AnchorErrorsConcreteFirst
import Sic4.AnchorErrorsSlotOutput

/-! Concrete checked inclusion-exclusion and graph identities. -/
namespace Sic4.Anchor.Slots.Concrete.First
open Graph Elim

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def aux (q : Fin 11) := if q.val < 7 then 0 else 1

def lengths : Fin 11 → ℕ := ![0,3,6,9,12,15,18,12,11,10,9]

def fragments : Fin 11 → ℕ := ![
  0x0,
  0x2448,
  0x82451208,
  0x2082451448208,
  0x82082451451208208,
  0x2082082451451448208208,
  0x82082082451451451208208208,
  0xc30da69a451448208,
  0x30c369a691450208,
  0xc30da69a450408,
  0x30c369a690410]

def input (q : Fin 11) : Arcs (Fin 3 ⊕ Fin (aux q)) :=
  let n := 3 + aux q
  letI : NeZero n := ⟨by unfold n; omega⟩
  (arcs n (fragments q) (lengths q)).map
    (Prod.map finSumFinEquiv.symm finSumFinEquiv.symm)

def output (i : Fin 89) := node (words i)

def ids : Fin 11 → Fin 5 → Fin 89 := ![
  ![0,1,1,1,2],
  ![3,4,4,5,6],
  ![7,8,8,9,10],
  ![11,13,13,15,17],
  ![18,23,23,27,30],
  ![31,37,37,42,45],
  ![46,53,53,59,62],
  ![63,66,70,73,75],
  ![77,65,81,72,74],
  ![82,64,85,71,69],
  ![86,11,88,11,13]]

def raw : Fin 11 → Sparse ℕ :=
  ![[],[],[],[(1,1)],[(2,1)],[(3,1)],[(4,1)],[(1,-50),(5,1)],[(1,-2)],[(1,10)],[(1,14)]]

def rad : Fin 11 → ℕ := ![1,5,1,5,1,5,1,1,5,1,5]

theorem fit (q : Fin 11) (n : ℕ) (h : n ≤ 3) : n + aux q ≤ 7 := by
  unfold aux
  split <;> omega

theorem hits : ∀ q,
    (output (ids q 0)).key = target finSumFinEquiv (fit q 3 (by decide)) (input q) ∧
    (output (ids q 1)).key = target finSumFinEquiv (fit q 2 (by decide))
      (mergeAnchors collapse01 (input q)) ∧
    (output (ids q 2)).key = target finSumFinEquiv (fit q 2 (by decide))
      (mergeAnchors collapse02 (input q)) ∧
    (output (ids q 3)).key = target finSumFinEquiv (fit q 2 (by decide))
      (mergeAnchors collapse12 (input q)) ∧
    (output (ids q 4)).key = target finSumFinEquiv (fit q 1 (by decide))
      (mergeAnchors collapseAll (input q)) := by
  decide +kernel

theorem checks : ∀ q,
    same (combineFive (output (ids q 0)).row (output (ids q 1)).row (output (ids q 2)).row
      (output (ids q 3)).row (output (ids q 4)).row) (raw q) = true ∧
    rad q = radicand (input q) ∧
    (input q).length ≤ 24 ∧ Balanced (input q) := by
  decide +kernel

def query (q : Fin 11) : Slots.Query output (input q) (raw q) (rad q) where
  unrestricted := ⟨ids q 0,_,finSumFinEquiv,fit q 3 (by decide),(hits q).1⟩
  first := ⟨ids q 1,_,finSumFinEquiv,fit q 2 (by decide),(hits q).2.1⟩
  second := ⟨ids q 2,_,finSumFinEquiv,fit q 2 (by decide),(hits q).2.2.1⟩
  third := ⟨ids q 3,_,finSumFinEquiv,fit q 2 (by decide),(hits q).2.2.2.1⟩
  all := ⟨ids q 4,_,finSumFinEquiv,fit q 1 (by decide),(hits q).2.2.2.2⟩
  check := (checks q).1
  parity := (checks q).2.1

theorem result (q : Fin 11) (S : SIC) :
    (Real.sqrt 5)^((input q).length % 2) * deltaDistinct S (input q) =
      Real.sqrt (rad q) * value (moments dictionary S) (raw q) :=
  (query q).sound (fun i => sound i S) (checks q).2.2.1 (checks q).2.2.2

end Sic4.Anchor.Slots.Concrete.First
