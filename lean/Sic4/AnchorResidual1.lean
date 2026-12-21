import Sic4.AnchorSegments
import Sic4.AnchorRawTable1
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed1 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 1 Data.rawTable1 i
    (p.number, p.mass))

private def cache1 (i : Fin 222) : Column :=
  let v := packed1.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq1 (i : Fin 222) : Prop :=
  cache1 i = first 1 Data.rawTable1 i

private instance (i) : Decidable (eq1 i) := by unfold eq1; infer_instance

private theorem eq1_0 : part eq1 0 := by decide +kernel
private theorem eq1_1 : part eq1 1 := by decide +kernel
private theorem eq1_2 : part eq1 2 := by decide +kernel
private theorem eq1_3 : part eq1 3 := by decide +kernel
private theorem eq1_4 : part eq1 4 := by decide +kernel
private theorem eq1_5 : part eq1 5 := by decide +kernel
private theorem eq1_6 : part eq1 6 := by decide +kernel
private theorem eq1_7 : part eq1 7 := by decide +kernel
private theorem eq1_8 : part eq1 8 := by decide +kernel
private theorem eq1_9 : part eq1 9 := by decide +kernel
private theorem eq1_10 : part eq1 10 := by decide +kernel
private theorem eq1_11 : part eq1 11 := by decide +kernel
private theorem eq1_12 : part eq1 12 := by decide +kernel
private theorem eq1_13 : part eq1 13 := by decide +kernel
private theorem eq1_14 : part eq1 14 := by decide +kernel
private theorem eq1_15 : part eq1 15 := by decide +kernel
private theorem eq1_16 : part eq1 16 := by decide +kernel
private theorem eq1_17 : part eq1 17 := by decide +kernel
private theorem eq1_18 : part eq1 18 := by decide +kernel
private theorem eq1_19 : part eq1 19 := by decide +kernel
private theorem eq1_20 : part eq1 20 := by decide +kernel
private theorem eq1_21 : part eq1 21 := by decide +kernel
private theorem eq1_22 : part eq1 22 := by decide +kernel
private theorem eq1_23 : part eq1 23 := by decide +kernel
private theorem eq1_24 : part eq1 24 := by decide +kernel
private theorem eq1_25 : part eq1 25 := by decide +kernel
private theorem eq1_26 : part eq1 26 := by decide +kernel
private theorem eq1_27 : part eq1 27 := by decide +kernel

private theorem all_eq1 : ∀ i, eq1 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq1_0
  · exact eq1_1
  · exact eq1_2
  · exact eq1_3
  · exact eq1_4
  · exact eq1_5
  · exact eq1_6
  · exact eq1_7
  · exact eq1_8
  · exact eq1_9
  · exact eq1_10
  · exact eq1_11
  · exact eq1_12
  · exact eq1_13
  · exact eq1_14
  · exact eq1_15
  · exact eq1_16
  · exact eq1_17
  · exact eq1_18
  · exact eq1_19
  · exact eq1_20
  · exact eq1_21
  · exact eq1_22
  · exact eq1_23
  · exact eq1_24
  · exact eq1_25
  · exact eq1_26
  · exact eq1_27

private def pivot1 (i : Fin 70) : Prop :=
  (rank 1:ℤ) * Columns.norm (rank 1) (leftCols (checked 1).pivot cache1 i) ≤ 2^444

private instance (i) : Decidable (pivot1 i) := by unfold pivot1; infer_instance

private theorem pivot1_0 : part pivot1 0 := by decide +kernel
private theorem pivot1_1 : part pivot1 1 := by decide +kernel
private theorem pivot1_2 : part pivot1 2 := by decide +kernel
private theorem pivot1_3 : part pivot1 3 := by decide +kernel
private theorem pivot1_4 : part pivot1 4 := by decide +kernel
private theorem pivot1_5 : part pivot1 5 := by decide +kernel
private theorem pivot1_6 : part pivot1 6 := by decide +kernel
private theorem pivot1_7 : part pivot1 7 := by decide +kernel
private theorem pivot1_8 : part pivot1 8 := by decide +kernel

private theorem all_pivot1 : ∀ i, pivot1 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot1_0
  · exact pivot1_1
  · exact pivot1_2
  · exact pivot1_3
  · exact pivot1_4
  · exact pivot1_5
  · exact pivot1_6
  · exact pivot1_7
  · exact pivot1_8

private def kernel1 (i : Fin 152) : Prop :=
  (extra 1:ℤ) * Columns.norm (rank 1) (rightCols (Y 1) cache1 i) ≤ 2^474

private instance (i) : Decidable (kernel1 i) := by unfold kernel1; infer_instance

private theorem kernel1_0 : part kernel1 0 := by decide +kernel
private theorem kernel1_1 : part kernel1 1 := by decide +kernel
private theorem kernel1_2 : part kernel1 2 := by decide +kernel
private theorem kernel1_3 : part kernel1 3 := by decide +kernel
private theorem kernel1_4 : part kernel1 4 := by decide +kernel
private theorem kernel1_5 : part kernel1 5 := by decide +kernel
private theorem kernel1_6 : part kernel1 6 := by decide +kernel
private theorem kernel1_7 : part kernel1 7 := by decide +kernel
private theorem kernel1_8 : part kernel1 8 := by decide +kernel
private theorem kernel1_9 : part kernel1 9 := by decide +kernel
private theorem kernel1_10 : part kernel1 10 := by decide +kernel
private theorem kernel1_11 : part kernel1 11 := by decide +kernel
private theorem kernel1_12 : part kernel1 12 := by decide +kernel
private theorem kernel1_13 : part kernel1 13 := by decide +kernel
private theorem kernel1_14 : part kernel1 14 := by decide +kernel
private theorem kernel1_15 : part kernel1 15 := by decide +kernel
private theorem kernel1_16 : part kernel1 16 := by decide +kernel
private theorem kernel1_17 : part kernel1 17 := by decide +kernel
private theorem kernel1_18 : part kernel1 18 := by decide +kernel

private theorem all_kernel1 : ∀ i, kernel1 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel1_0
  · exact kernel1_1
  · exact kernel1_2
  · exact kernel1_3
  · exact kernel1_4
  · exact kernel1_5
  · exact kernel1_6
  · exact kernel1_7
  · exact kernel1_8
  · exact kernel1_9
  · exact kernel1_10
  · exact kernel1_11
  · exact kernel1_12
  · exact kernel1_13
  · exact kernel1_14
  · exact kernel1_15
  · exact kernel1_16
  · exact kernel1_17
  · exact kernel1_18

theorem residual1 : Defect 1 Data.rawTable1 ∧ Null 1 Data.rawTable1 :=
  Columns.certify 1 Data.rawTable1 cache1 all_eq1 all_pivot1 all_kernel1

end Sic4.Anchor.Pivots
