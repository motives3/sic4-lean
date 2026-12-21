import Sic4.AnchorSegments
import Sic4.AnchorRawTable2
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed2 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 2 Data.rawTable2 i
    (p.number, p.mass))

private def cache2 (i : Fin 176) : Column :=
  let v := packed2.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq2 (i : Fin 176) : Prop :=
  cache2 i = first 2 Data.rawTable2 i

private instance (i) : Decidable (eq2 i) := by unfold eq2; infer_instance

private theorem eq2_0 : part eq2 0 := by decide +kernel
private theorem eq2_1 : part eq2 1 := by decide +kernel
private theorem eq2_2 : part eq2 2 := by decide +kernel
private theorem eq2_3 : part eq2 3 := by decide +kernel
private theorem eq2_4 : part eq2 4 := by decide +kernel
private theorem eq2_5 : part eq2 5 := by decide +kernel
private theorem eq2_6 : part eq2 6 := by decide +kernel
private theorem eq2_7 : part eq2 7 := by decide +kernel
private theorem eq2_8 : part eq2 8 := by decide +kernel
private theorem eq2_9 : part eq2 9 := by decide +kernel
private theorem eq2_10 : part eq2 10 := by decide +kernel
private theorem eq2_11 : part eq2 11 := by decide +kernel
private theorem eq2_12 : part eq2 12 := by decide +kernel
private theorem eq2_13 : part eq2 13 := by decide +kernel
private theorem eq2_14 : part eq2 14 := by decide +kernel
private theorem eq2_15 : part eq2 15 := by decide +kernel
private theorem eq2_16 : part eq2 16 := by decide +kernel
private theorem eq2_17 : part eq2 17 := by decide +kernel
private theorem eq2_18 : part eq2 18 := by decide +kernel
private theorem eq2_19 : part eq2 19 := by decide +kernel
private theorem eq2_20 : part eq2 20 := by decide +kernel
private theorem eq2_21 : part eq2 21 := by decide +kernel

private theorem all_eq2 : ∀ i, eq2 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq2_0
  · exact eq2_1
  · exact eq2_2
  · exact eq2_3
  · exact eq2_4
  · exact eq2_5
  · exact eq2_6
  · exact eq2_7
  · exact eq2_8
  · exact eq2_9
  · exact eq2_10
  · exact eq2_11
  · exact eq2_12
  · exact eq2_13
  · exact eq2_14
  · exact eq2_15
  · exact eq2_16
  · exact eq2_17
  · exact eq2_18
  · exact eq2_19
  · exact eq2_20
  · exact eq2_21

private def pivot2 (i : Fin 70) : Prop :=
  (rank 2:ℤ) * Columns.norm (rank 2) (leftCols (checked 2).pivot cache2 i) ≤ 2^444

private instance (i) : Decidable (pivot2 i) := by unfold pivot2; infer_instance

private theorem pivot2_0 : part pivot2 0 := by decide +kernel
private theorem pivot2_1 : part pivot2 1 := by decide +kernel
private theorem pivot2_2 : part pivot2 2 := by decide +kernel
private theorem pivot2_3 : part pivot2 3 := by decide +kernel
private theorem pivot2_4 : part pivot2 4 := by decide +kernel
private theorem pivot2_5 : part pivot2 5 := by decide +kernel
private theorem pivot2_6 : part pivot2 6 := by decide +kernel
private theorem pivot2_7 : part pivot2 7 := by decide +kernel
private theorem pivot2_8 : part pivot2 8 := by decide +kernel

private theorem all_pivot2 : ∀ i, pivot2 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot2_0
  · exact pivot2_1
  · exact pivot2_2
  · exact pivot2_3
  · exact pivot2_4
  · exact pivot2_5
  · exact pivot2_6
  · exact pivot2_7
  · exact pivot2_8

private def kernel2 (i : Fin 106) : Prop :=
  (extra 2:ℤ) * Columns.norm (rank 2) (rightCols (Y 2) cache2 i) ≤ 2^474

private instance (i) : Decidable (kernel2 i) := by unfold kernel2; infer_instance

private theorem kernel2_0 : part kernel2 0 := by decide +kernel
private theorem kernel2_1 : part kernel2 1 := by decide +kernel
private theorem kernel2_2 : part kernel2 2 := by decide +kernel
private theorem kernel2_3 : part kernel2 3 := by decide +kernel
private theorem kernel2_4 : part kernel2 4 := by decide +kernel
private theorem kernel2_5 : part kernel2 5 := by decide +kernel
private theorem kernel2_6 : part kernel2 6 := by decide +kernel
private theorem kernel2_7 : part kernel2 7 := by decide +kernel
private theorem kernel2_8 : part kernel2 8 := by decide +kernel
private theorem kernel2_9 : part kernel2 9 := by decide +kernel
private theorem kernel2_10 : part kernel2 10 := by decide +kernel
private theorem kernel2_11 : part kernel2 11 := by decide +kernel
private theorem kernel2_12 : part kernel2 12 := by decide +kernel
private theorem kernel2_13 : part kernel2 13 := by decide +kernel

private theorem all_kernel2 : ∀ i, kernel2 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel2_0
  · exact kernel2_1
  · exact kernel2_2
  · exact kernel2_3
  · exact kernel2_4
  · exact kernel2_5
  · exact kernel2_6
  · exact kernel2_7
  · exact kernel2_8
  · exact kernel2_9
  · exact kernel2_10
  · exact kernel2_11
  · exact kernel2_12
  · exact kernel2_13

theorem residual2 : Defect 2 Data.rawTable2 ∧ Null 2 Data.rawTable2 :=
  Columns.certify 2 Data.rawTable2 cache2 all_eq2 all_pivot2 all_kernel2

end Sic4.Anchor.Pivots
