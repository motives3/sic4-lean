import Sic4.AnchorSegments
import Sic4.AnchorRawTable7
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed7 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 7 Data.rawTable7 i
    (p.number, p.mass))

private def cache7 (i : Fin 79) : Column :=
  let v := packed7.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq7 (i : Fin 79) : Prop :=
  cache7 i = first 7 Data.rawTable7 i

private instance (i) : Decidable (eq7 i) := by unfold eq7; infer_instance

private theorem eq7_0 : part eq7 0 := by decide +kernel
private theorem eq7_1 : part eq7 1 := by decide +kernel
private theorem eq7_2 : part eq7 2 := by decide +kernel
private theorem eq7_3 : part eq7 3 := by decide +kernel
private theorem eq7_4 : part eq7 4 := by decide +kernel
private theorem eq7_5 : part eq7 5 := by decide +kernel
private theorem eq7_6 : part eq7 6 := by decide +kernel
private theorem eq7_7 : part eq7 7 := by decide +kernel
private theorem eq7_8 : part eq7 8 := by decide +kernel
private theorem eq7_9 : part eq7 9 := by decide +kernel

private theorem all_eq7 : ∀ i, eq7 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq7_0
  · exact eq7_1
  · exact eq7_2
  · exact eq7_3
  · exact eq7_4
  · exact eq7_5
  · exact eq7_6
  · exact eq7_7
  · exact eq7_8
  · exact eq7_9

private def pivot7 (i : Fin 70) : Prop :=
  (rank 7:ℤ) * Columns.norm (rank 7) (leftCols (checked 7).pivot cache7 i) ≤ 2^444

private instance (i) : Decidable (pivot7 i) := by unfold pivot7; infer_instance

private theorem pivot7_0 : part pivot7 0 := by decide +kernel
private theorem pivot7_1 : part pivot7 1 := by decide +kernel
private theorem pivot7_2 : part pivot7 2 := by decide +kernel
private theorem pivot7_3 : part pivot7 3 := by decide +kernel
private theorem pivot7_4 : part pivot7 4 := by decide +kernel
private theorem pivot7_5 : part pivot7 5 := by decide +kernel
private theorem pivot7_6 : part pivot7 6 := by decide +kernel
private theorem pivot7_7 : part pivot7 7 := by decide +kernel
private theorem pivot7_8 : part pivot7 8 := by decide +kernel

private theorem all_pivot7 : ∀ i, pivot7 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot7_0
  · exact pivot7_1
  · exact pivot7_2
  · exact pivot7_3
  · exact pivot7_4
  · exact pivot7_5
  · exact pivot7_6
  · exact pivot7_7
  · exact pivot7_8

private def kernel7 (i : Fin 9) : Prop :=
  (extra 7:ℤ) * Columns.norm (rank 7) (rightCols (Y 7) cache7 i) ≤ 2^474

private instance (i) : Decidable (kernel7 i) := by unfold kernel7; infer_instance

private theorem kernel7_0 : part kernel7 0 := by decide +kernel
private theorem kernel7_1 : part kernel7 1 := by decide +kernel

private theorem all_kernel7 : ∀ i, kernel7 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel7_0
  · exact kernel7_1

theorem residual7 : Defect 7 Data.rawTable7 ∧ Null 7 Data.rawTable7 :=
  Columns.certify 7 Data.rawTable7 cache7 all_eq7 all_pivot7 all_kernel7

end Sic4.Anchor.Pivots
