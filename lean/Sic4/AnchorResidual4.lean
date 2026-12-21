import Sic4.AnchorSegments
import Sic4.AnchorRawTable4
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed4 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 4 Data.rawTable4 i
    (p.number, p.mass))

private def cache4 (i : Fin 121) : Column :=
  let v := packed4.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq4 (i : Fin 121) : Prop :=
  cache4 i = first 4 Data.rawTable4 i

private instance (i) : Decidable (eq4 i) := by unfold eq4; infer_instance

private theorem eq4_0 : part eq4 0 := by decide +kernel
private theorem eq4_1 : part eq4 1 := by decide +kernel
private theorem eq4_2 : part eq4 2 := by decide +kernel
private theorem eq4_3 : part eq4 3 := by decide +kernel
private theorem eq4_4 : part eq4 4 := by decide +kernel
private theorem eq4_5 : part eq4 5 := by decide +kernel
private theorem eq4_6 : part eq4 6 := by decide +kernel
private theorem eq4_7 : part eq4 7 := by decide +kernel
private theorem eq4_8 : part eq4 8 := by decide +kernel
private theorem eq4_9 : part eq4 9 := by decide +kernel
private theorem eq4_10 : part eq4 10 := by decide +kernel
private theorem eq4_11 : part eq4 11 := by decide +kernel
private theorem eq4_12 : part eq4 12 := by decide +kernel
private theorem eq4_13 : part eq4 13 := by decide +kernel
private theorem eq4_14 : part eq4 14 := by decide +kernel
private theorem eq4_15 : part eq4 15 := by decide +kernel

private theorem all_eq4 : ∀ i, eq4 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq4_0
  · exact eq4_1
  · exact eq4_2
  · exact eq4_3
  · exact eq4_4
  · exact eq4_5
  · exact eq4_6
  · exact eq4_7
  · exact eq4_8
  · exact eq4_9
  · exact eq4_10
  · exact eq4_11
  · exact eq4_12
  · exact eq4_13
  · exact eq4_14
  · exact eq4_15

private def pivot4 (i : Fin 70) : Prop :=
  (rank 4:ℤ) * Columns.norm (rank 4) (leftCols (checked 4).pivot cache4 i) ≤ 2^444

private instance (i) : Decidable (pivot4 i) := by unfold pivot4; infer_instance

private theorem pivot4_0 : part pivot4 0 := by decide +kernel
private theorem pivot4_1 : part pivot4 1 := by decide +kernel
private theorem pivot4_2 : part pivot4 2 := by decide +kernel
private theorem pivot4_3 : part pivot4 3 := by decide +kernel
private theorem pivot4_4 : part pivot4 4 := by decide +kernel
private theorem pivot4_5 : part pivot4 5 := by decide +kernel
private theorem pivot4_6 : part pivot4 6 := by decide +kernel
private theorem pivot4_7 : part pivot4 7 := by decide +kernel
private theorem pivot4_8 : part pivot4 8 := by decide +kernel

private theorem all_pivot4 : ∀ i, pivot4 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot4_0
  · exact pivot4_1
  · exact pivot4_2
  · exact pivot4_3
  · exact pivot4_4
  · exact pivot4_5
  · exact pivot4_6
  · exact pivot4_7
  · exact pivot4_8

private def kernel4 (i : Fin 51) : Prop :=
  (extra 4:ℤ) * Columns.norm (rank 4) (rightCols (Y 4) cache4 i) ≤ 2^474

private instance (i) : Decidable (kernel4 i) := by unfold kernel4; infer_instance

private theorem kernel4_0 : part kernel4 0 := by decide +kernel
private theorem kernel4_1 : part kernel4 1 := by decide +kernel
private theorem kernel4_2 : part kernel4 2 := by decide +kernel
private theorem kernel4_3 : part kernel4 3 := by decide +kernel
private theorem kernel4_4 : part kernel4 4 := by decide +kernel
private theorem kernel4_5 : part kernel4 5 := by decide +kernel
private theorem kernel4_6 : part kernel4 6 := by decide +kernel

private theorem all_kernel4 : ∀ i, kernel4 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel4_0
  · exact kernel4_1
  · exact kernel4_2
  · exact kernel4_3
  · exact kernel4_4
  · exact kernel4_5
  · exact kernel4_6

theorem residual4 : Defect 4 Data.rawTable4 ∧ Null 4 Data.rawTable4 :=
  Columns.certify 4 Data.rawTable4 cache4 all_eq4 all_pivot4 all_kernel4

end Sic4.Anchor.Pivots
