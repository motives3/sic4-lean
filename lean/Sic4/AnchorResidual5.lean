import Sic4.AnchorSegments
import Sic4.AnchorRawTable5
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed5 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 5 Data.rawTable5 i
    (p.number, p.mass))

private def cache5 (i : Fin 84) : Column :=
  let v := packed5.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq5 (i : Fin 84) : Prop :=
  cache5 i = first 5 Data.rawTable5 i

private instance (i) : Decidable (eq5 i) := by unfold eq5; infer_instance

private theorem eq5_0 : part eq5 0 := by decide +kernel
private theorem eq5_1 : part eq5 1 := by decide +kernel
private theorem eq5_2 : part eq5 2 := by decide +kernel
private theorem eq5_3 : part eq5 3 := by decide +kernel
private theorem eq5_4 : part eq5 4 := by decide +kernel
private theorem eq5_5 : part eq5 5 := by decide +kernel
private theorem eq5_6 : part eq5 6 := by decide +kernel
private theorem eq5_7 : part eq5 7 := by decide +kernel
private theorem eq5_8 : part eq5 8 := by decide +kernel
private theorem eq5_9 : part eq5 9 := by decide +kernel
private theorem eq5_10 : part eq5 10 := by decide +kernel

private theorem all_eq5 : ∀ i, eq5 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq5_0
  · exact eq5_1
  · exact eq5_2
  · exact eq5_3
  · exact eq5_4
  · exact eq5_5
  · exact eq5_6
  · exact eq5_7
  · exact eq5_8
  · exact eq5_9
  · exact eq5_10

private def pivot5 (i : Fin 70) : Prop :=
  (rank 5:ℤ) * Columns.norm (rank 5) (leftCols (checked 5).pivot cache5 i) ≤ 2^444

private instance (i) : Decidable (pivot5 i) := by unfold pivot5; infer_instance

private theorem pivot5_0 : part pivot5 0 := by decide +kernel
private theorem pivot5_1 : part pivot5 1 := by decide +kernel
private theorem pivot5_2 : part pivot5 2 := by decide +kernel
private theorem pivot5_3 : part pivot5 3 := by decide +kernel
private theorem pivot5_4 : part pivot5 4 := by decide +kernel
private theorem pivot5_5 : part pivot5 5 := by decide +kernel
private theorem pivot5_6 : part pivot5 6 := by decide +kernel
private theorem pivot5_7 : part pivot5 7 := by decide +kernel
private theorem pivot5_8 : part pivot5 8 := by decide +kernel

private theorem all_pivot5 : ∀ i, pivot5 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot5_0
  · exact pivot5_1
  · exact pivot5_2
  · exact pivot5_3
  · exact pivot5_4
  · exact pivot5_5
  · exact pivot5_6
  · exact pivot5_7
  · exact pivot5_8

private def kernel5 (i : Fin 14) : Prop :=
  (extra 5:ℤ) * Columns.norm (rank 5) (rightCols (Y 5) cache5 i) ≤ 2^474

private instance (i) : Decidable (kernel5 i) := by unfold kernel5; infer_instance

private theorem kernel5_0 : part kernel5 0 := by decide +kernel
private theorem kernel5_1 : part kernel5 1 := by decide +kernel

private theorem all_kernel5 : ∀ i, kernel5 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel5_0
  · exact kernel5_1

theorem residual5 : Defect 5 Data.rawTable5 ∧ Null 5 Data.rawTable5 :=
  Columns.certify 5 Data.rawTable5 cache5 all_eq5 all_pivot5 all_kernel5

end Sic4.Anchor.Pivots
