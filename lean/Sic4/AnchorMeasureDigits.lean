import Sic4.AnchorExpand
import Sic4.AnchorColumns
import Mathlib.Tactic.Eval

/-! # Signed 416-bit parameter rows for the diagonal measurements

The input has 99-bit biased digits. The cache holds one signed integer
per row, with the coefficient at index zero in the least significant lane.
-/

namespace Sic4.Anchor.Data

open Finset
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

def expand416 : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, z => piece z 0 + (expand416 n (z >>> 99) <<< 416)

theorem expand416_correct (n z : ℕ) :
    expand416 n z = Columns.join (fun j : Fin n => piece z j.val) := by
  induction n generalizing z with
  | zero => simp [expand416, Columns.join]
  | succ n ih =>
    rw [expand416, ih, Int.shiftLeft_eq, Columns.join, Columns.join, Fin.sum_univ_succ]
    simp only [Fin.val_succ, shift_piece, Fin.val_zero, pow_zero, mul_one, sum_mul,
      pow_succ, Columns.base, mul_assoc]

def source416 (i : Fin 539) : ℤ := expand416 539 (changeRows i)

theorem source416_ok (i : Fin 539) : source416 i = Columns.join (parameter i) :=
  expand416_correct _ _

private def cached416 : List (List ℤ) := eval%
  ((List.range 17).map fun i => (List.range 32).map fun j =>
    if h : 32*i+j < 539 then source416 ⟨32*i+j,h⟩ else 0)

def param416 (i : Fin 539) : ℤ :=
  (cached416.getD (i.val / 32) []).getD (i.val % 32) 0

end Sic4.Anchor.Data
