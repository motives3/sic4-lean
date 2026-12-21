import Sic4.AnchorSegments
import Sic4.AnchorRawTable3
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed3 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 3 Data.rawTable3 i
    (p.number, p.mass))

private def cache3 (i : Fin 156) : Column :=
  let v := packed3.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq3 (i : Fin 156) : Prop :=
  cache3 i = first 3 Data.rawTable3 i

private instance (i) : Decidable (eq3 i) := by unfold eq3; infer_instance

private theorem eq3_0 : part eq3 0 := by decide +kernel
private theorem eq3_1 : part eq3 1 := by decide +kernel
private theorem eq3_2 : part eq3 2 := by decide +kernel
private theorem eq3_3 : part eq3 3 := by decide +kernel
private theorem eq3_4 : part eq3 4 := by decide +kernel
private theorem eq3_5 : part eq3 5 := by decide +kernel
private theorem eq3_6 : part eq3 6 := by decide +kernel
private theorem eq3_7 : part eq3 7 := by decide +kernel
private theorem eq3_8 : part eq3 8 := by decide +kernel
private theorem eq3_9 : part eq3 9 := by decide +kernel
private theorem eq3_10 : part eq3 10 := by decide +kernel
private theorem eq3_11 : part eq3 11 := by decide +kernel
private theorem eq3_12 : part eq3 12 := by decide +kernel
private theorem eq3_13 : part eq3 13 := by decide +kernel
private theorem eq3_14 : part eq3 14 := by decide +kernel
private theorem eq3_15 : part eq3 15 := by decide +kernel
private theorem eq3_16 : part eq3 16 := by decide +kernel
private theorem eq3_17 : part eq3 17 := by decide +kernel
private theorem eq3_18 : part eq3 18 := by decide +kernel
private theorem eq3_19 : part eq3 19 := by decide +kernel

private theorem all_eq3 : ∀ i, eq3 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq3_0
  · exact eq3_1
  · exact eq3_2
  · exact eq3_3
  · exact eq3_4
  · exact eq3_5
  · exact eq3_6
  · exact eq3_7
  · exact eq3_8
  · exact eq3_9
  · exact eq3_10
  · exact eq3_11
  · exact eq3_12
  · exact eq3_13
  · exact eq3_14
  · exact eq3_15
  · exact eq3_16
  · exact eq3_17
  · exact eq3_18
  · exact eq3_19

private def pivot3 (i : Fin 70) : Prop :=
  (rank 3:ℤ) * Columns.norm (rank 3) (leftCols (checked 3).pivot cache3 i) ≤ 2^444

private instance (i) : Decidable (pivot3 i) := by unfold pivot3; infer_instance

private theorem pivot3_0 : part pivot3 0 := by decide +kernel
private theorem pivot3_1 : part pivot3 1 := by decide +kernel
private theorem pivot3_2 : part pivot3 2 := by decide +kernel
private theorem pivot3_3 : part pivot3 3 := by decide +kernel
private theorem pivot3_4 : part pivot3 4 := by decide +kernel
private theorem pivot3_5 : part pivot3 5 := by decide +kernel
private theorem pivot3_6 : part pivot3 6 := by decide +kernel
private theorem pivot3_7 : part pivot3 7 := by decide +kernel
private theorem pivot3_8 : part pivot3 8 := by decide +kernel

private theorem all_pivot3 : ∀ i, pivot3 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot3_0
  · exact pivot3_1
  · exact pivot3_2
  · exact pivot3_3
  · exact pivot3_4
  · exact pivot3_5
  · exact pivot3_6
  · exact pivot3_7
  · exact pivot3_8

private def kernel3 (i : Fin 86) : Prop :=
  (extra 3:ℤ) * Columns.norm (rank 3) (rightCols (Y 3) cache3 i) ≤ 2^474

private instance (i) : Decidable (kernel3 i) := by unfold kernel3; infer_instance

private theorem kernel3_0 : part kernel3 0 := by decide +kernel
private theorem kernel3_1 : part kernel3 1 := by decide +kernel
private theorem kernel3_2 : part kernel3 2 := by decide +kernel
private theorem kernel3_3 : part kernel3 3 := by decide +kernel
private theorem kernel3_4 : part kernel3 4 := by decide +kernel
private theorem kernel3_5 : part kernel3 5 := by decide +kernel
private theorem kernel3_6 : part kernel3 6 := by decide +kernel
private theorem kernel3_7 : part kernel3 7 := by decide +kernel
private theorem kernel3_8 : part kernel3 8 := by decide +kernel
private theorem kernel3_9 : part kernel3 9 := by decide +kernel
private theorem kernel3_10 : part kernel3 10 := by decide +kernel

private theorem all_kernel3 : ∀ i, kernel3 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel3_0
  · exact kernel3_1
  · exact kernel3_2
  · exact kernel3_3
  · exact kernel3_4
  · exact kernel3_5
  · exact kernel3_6
  · exact kernel3_7
  · exact kernel3_8
  · exact kernel3_9
  · exact kernel3_10

theorem residual3 : Defect 3 Data.rawTable3 ∧ Null 3 Data.rawTable3 :=
  Columns.certify 3 Data.rawTable3 cache3 all_eq3 all_pivot3 all_kernel3

end Sic4.Anchor.Pivots
