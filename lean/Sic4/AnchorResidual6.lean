import Sic4.AnchorSegments
import Sic4.AnchorRawTable6
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed6 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 6 Data.rawTable6 i
    (p.number, p.mass))

private def cache6 (i : Fin 99) : Column :=
  let v := packed6.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq6 (i : Fin 99) : Prop :=
  cache6 i = first 6 Data.rawTable6 i

private instance (i) : Decidable (eq6 i) := by unfold eq6; infer_instance

private theorem eq6_0 : part eq6 0 := by decide +kernel
private theorem eq6_1 : part eq6 1 := by decide +kernel
private theorem eq6_2 : part eq6 2 := by decide +kernel
private theorem eq6_3 : part eq6 3 := by decide +kernel
private theorem eq6_4 : part eq6 4 := by decide +kernel
private theorem eq6_5 : part eq6 5 := by decide +kernel
private theorem eq6_6 : part eq6 6 := by decide +kernel
private theorem eq6_7 : part eq6 7 := by decide +kernel
private theorem eq6_8 : part eq6 8 := by decide +kernel
private theorem eq6_9 : part eq6 9 := by decide +kernel
private theorem eq6_10 : part eq6 10 := by decide +kernel
private theorem eq6_11 : part eq6 11 := by decide +kernel
private theorem eq6_12 : part eq6 12 := by decide +kernel

private theorem all_eq6 : ∀ i, eq6 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq6_0
  · exact eq6_1
  · exact eq6_2
  · exact eq6_3
  · exact eq6_4
  · exact eq6_5
  · exact eq6_6
  · exact eq6_7
  · exact eq6_8
  · exact eq6_9
  · exact eq6_10
  · exact eq6_11
  · exact eq6_12

private def pivot6 (i : Fin 70) : Prop :=
  (rank 6:ℤ) * Columns.norm (rank 6) (leftCols (checked 6).pivot cache6 i) ≤ 2^444

private instance (i) : Decidable (pivot6 i) := by unfold pivot6; infer_instance

private theorem pivot6_0 : part pivot6 0 := by decide +kernel
private theorem pivot6_1 : part pivot6 1 := by decide +kernel
private theorem pivot6_2 : part pivot6 2 := by decide +kernel
private theorem pivot6_3 : part pivot6 3 := by decide +kernel
private theorem pivot6_4 : part pivot6 4 := by decide +kernel
private theorem pivot6_5 : part pivot6 5 := by decide +kernel
private theorem pivot6_6 : part pivot6 6 := by decide +kernel
private theorem pivot6_7 : part pivot6 7 := by decide +kernel
private theorem pivot6_8 : part pivot6 8 := by decide +kernel

private theorem all_pivot6 : ∀ i, pivot6 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot6_0
  · exact pivot6_1
  · exact pivot6_2
  · exact pivot6_3
  · exact pivot6_4
  · exact pivot6_5
  · exact pivot6_6
  · exact pivot6_7
  · exact pivot6_8

private def kernel6 (i : Fin 29) : Prop :=
  (extra 6:ℤ) * Columns.norm (rank 6) (rightCols (Y 6) cache6 i) ≤ 2^474

private instance (i) : Decidable (kernel6 i) := by unfold kernel6; infer_instance

private theorem kernel6_0 : part kernel6 0 := by decide +kernel
private theorem kernel6_1 : part kernel6 1 := by decide +kernel
private theorem kernel6_2 : part kernel6 2 := by decide +kernel
private theorem kernel6_3 : part kernel6 3 := by decide +kernel

private theorem all_kernel6 : ∀ i, kernel6 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel6_0
  · exact kernel6_1
  · exact kernel6_2
  · exact kernel6_3

theorem residual6 : Defect 6 Data.rawTable6 ∧ Null 6 Data.rawTable6 :=
  Columns.certify 6 Data.rawTable6 cache6 all_eq6 all_pivot6 all_kernel6

end Sic4.Anchor.Pivots
