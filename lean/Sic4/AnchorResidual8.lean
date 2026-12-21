import Sic4.AnchorSegments
import Sic4.AnchorRawTable8
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed8 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 8 Data.rawTable8 i
    (p.number, p.mass))

private def cache8 (i : Fin 58) : Column :=
  let v := packed8.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq8 (i : Fin 58) : Prop :=
  cache8 i = first 8 Data.rawTable8 i

private instance (i) : Decidable (eq8 i) := by unfold eq8; infer_instance

private theorem eq8_0 : part eq8 0 := by decide +kernel
private theorem eq8_1 : part eq8 1 := by decide +kernel
private theorem eq8_2 : part eq8 2 := by decide +kernel
private theorem eq8_3 : part eq8 3 := by decide +kernel
private theorem eq8_4 : part eq8 4 := by decide +kernel
private theorem eq8_5 : part eq8 5 := by decide +kernel
private theorem eq8_6 : part eq8 6 := by decide +kernel
private theorem eq8_7 : part eq8 7 := by decide +kernel

private theorem all_eq8 : ∀ i, eq8 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq8_0
  · exact eq8_1
  · exact eq8_2
  · exact eq8_3
  · exact eq8_4
  · exact eq8_5
  · exact eq8_6
  · exact eq8_7

private def pivot8 (i : Fin 57) : Prop :=
  (rank 8:ℤ) * Columns.norm (rank 8) (leftCols (checked 8).pivot cache8 i) ≤ 2^444

private instance (i) : Decidable (pivot8 i) := by unfold pivot8; infer_instance

private theorem pivot8_0 : part pivot8 0 := by decide +kernel
private theorem pivot8_1 : part pivot8 1 := by decide +kernel
private theorem pivot8_2 : part pivot8 2 := by decide +kernel
private theorem pivot8_3 : part pivot8 3 := by decide +kernel
private theorem pivot8_4 : part pivot8 4 := by decide +kernel
private theorem pivot8_5 : part pivot8 5 := by decide +kernel
private theorem pivot8_6 : part pivot8 6 := by decide +kernel
private theorem pivot8_7 : part pivot8 7 := by decide +kernel

private theorem all_pivot8 : ∀ i, pivot8 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot8_0
  · exact pivot8_1
  · exact pivot8_2
  · exact pivot8_3
  · exact pivot8_4
  · exact pivot8_5
  · exact pivot8_6
  · exact pivot8_7

private def kernel8 (i : Fin 1) : Prop :=
  (extra 8:ℤ) * Columns.norm (rank 8) (rightCols (Y 8) cache8 i) ≤ 2^474

private instance (i) : Decidable (kernel8 i) := by unfold kernel8; infer_instance

private theorem kernel8_0 : part kernel8 0 := by decide +kernel

private theorem all_kernel8 : ∀ i, kernel8 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel8_0

theorem residual8 : Defect 8 Data.rawTable8 ∧ Null 8 Data.rawTable8 :=
  Columns.certify 8 Data.rawTable8 cache8 all_eq8 all_pivot8 all_kernel8

end Sic4.Anchor.Pivots
