import Sic4.AnchorSegments
import Sic4.AnchorRawTable0
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed0 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 0 Data.rawTable0 i
    (p.number, p.mass))

private def cache0 (i : Fin 242) : Column :=
  let v := packed0.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq0 (i : Fin 242) : Prop :=
  cache0 i = first 0 Data.rawTable0 i

private instance (i) : Decidable (eq0 i) := by unfold eq0; infer_instance

private theorem eq0_0 : part eq0 0 := by decide +kernel
private theorem eq0_1 : part eq0 1 := by decide +kernel
private theorem eq0_2 : part eq0 2 := by decide +kernel
private theorem eq0_3 : part eq0 3 := by decide +kernel
private theorem eq0_4 : part eq0 4 := by decide +kernel
private theorem eq0_5 : part eq0 5 := by decide +kernel
private theorem eq0_6 : part eq0 6 := by decide +kernel
private theorem eq0_7 : part eq0 7 := by decide +kernel
private theorem eq0_8 : part eq0 8 := by decide +kernel
private theorem eq0_9 : part eq0 9 := by decide +kernel
private theorem eq0_10 : part eq0 10 := by decide +kernel
private theorem eq0_11 : part eq0 11 := by decide +kernel
private theorem eq0_12 : part eq0 12 := by decide +kernel
private theorem eq0_13 : part eq0 13 := by decide +kernel
private theorem eq0_14 : part eq0 14 := by decide +kernel
private theorem eq0_15 : part eq0 15 := by decide +kernel
private theorem eq0_16 : part eq0 16 := by decide +kernel
private theorem eq0_17 : part eq0 17 := by decide +kernel
private theorem eq0_18 : part eq0 18 := by decide +kernel
private theorem eq0_19 : part eq0 19 := by decide +kernel
private theorem eq0_20 : part eq0 20 := by decide +kernel
private theorem eq0_21 : part eq0 21 := by decide +kernel
private theorem eq0_22 : part eq0 22 := by decide +kernel
private theorem eq0_23 : part eq0 23 := by decide +kernel
private theorem eq0_24 : part eq0 24 := by decide +kernel
private theorem eq0_25 : part eq0 25 := by decide +kernel
private theorem eq0_26 : part eq0 26 := by decide +kernel
private theorem eq0_27 : part eq0 27 := by decide +kernel
private theorem eq0_28 : part eq0 28 := by decide +kernel
private theorem eq0_29 : part eq0 29 := by decide +kernel
private theorem eq0_30 : part eq0 30 := by decide +kernel

private theorem all_eq0 : ∀ i, eq0 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq0_0
  · exact eq0_1
  · exact eq0_2
  · exact eq0_3
  · exact eq0_4
  · exact eq0_5
  · exact eq0_6
  · exact eq0_7
  · exact eq0_8
  · exact eq0_9
  · exact eq0_10
  · exact eq0_11
  · exact eq0_12
  · exact eq0_13
  · exact eq0_14
  · exact eq0_15
  · exact eq0_16
  · exact eq0_17
  · exact eq0_18
  · exact eq0_19
  · exact eq0_20
  · exact eq0_21
  · exact eq0_22
  · exact eq0_23
  · exact eq0_24
  · exact eq0_25
  · exact eq0_26
  · exact eq0_27
  · exact eq0_28
  · exact eq0_29
  · exact eq0_30

private def pivot0 (i : Fin 70) : Prop :=
  (rank 0:ℤ) * Columns.norm (rank 0) (leftCols (checked 0).pivot cache0 i) ≤ 2^444

private instance (i) : Decidable (pivot0 i) := by unfold pivot0; infer_instance

private theorem pivot0_0 : part pivot0 0 := by decide +kernel
private theorem pivot0_1 : part pivot0 1 := by decide +kernel
private theorem pivot0_2 : part pivot0 2 := by decide +kernel
private theorem pivot0_3 : part pivot0 3 := by decide +kernel
private theorem pivot0_4 : part pivot0 4 := by decide +kernel
private theorem pivot0_5 : part pivot0 5 := by decide +kernel
private theorem pivot0_6 : part pivot0 6 := by decide +kernel
private theorem pivot0_7 : part pivot0 7 := by decide +kernel
private theorem pivot0_8 : part pivot0 8 := by decide +kernel

private theorem all_pivot0 : ∀ i, pivot0 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot0_0
  · exact pivot0_1
  · exact pivot0_2
  · exact pivot0_3
  · exact pivot0_4
  · exact pivot0_5
  · exact pivot0_6
  · exact pivot0_7
  · exact pivot0_8

private def kernel0 (i : Fin 172) : Prop :=
  (extra 0:ℤ) * Columns.norm (rank 0) (rightCols (Y 0) cache0 i) ≤ 2^474

private instance (i) : Decidable (kernel0 i) := by unfold kernel0; infer_instance

private theorem kernel0_0 : part kernel0 0 := by decide +kernel
private theorem kernel0_1 : part kernel0 1 := by decide +kernel
private theorem kernel0_2 : part kernel0 2 := by decide +kernel
private theorem kernel0_3 : part kernel0 3 := by decide +kernel
private theorem kernel0_4 : part kernel0 4 := by decide +kernel
private theorem kernel0_5 : part kernel0 5 := by decide +kernel
private theorem kernel0_6 : part kernel0 6 := by decide +kernel
private theorem kernel0_7 : part kernel0 7 := by decide +kernel
private theorem kernel0_8 : part kernel0 8 := by decide +kernel
private theorem kernel0_9 : part kernel0 9 := by decide +kernel
private theorem kernel0_10 : part kernel0 10 := by decide +kernel
private theorem kernel0_11 : part kernel0 11 := by decide +kernel
private theorem kernel0_12 : part kernel0 12 := by decide +kernel
private theorem kernel0_13 : part kernel0 13 := by decide +kernel
private theorem kernel0_14 : part kernel0 14 := by decide +kernel
private theorem kernel0_15 : part kernel0 15 := by decide +kernel
private theorem kernel0_16 : part kernel0 16 := by decide +kernel
private theorem kernel0_17 : part kernel0 17 := by decide +kernel
private theorem kernel0_18 : part kernel0 18 := by decide +kernel
private theorem kernel0_19 : part kernel0 19 := by decide +kernel
private theorem kernel0_20 : part kernel0 20 := by decide +kernel
private theorem kernel0_21 : part kernel0 21 := by decide +kernel

private theorem all_kernel0 : ∀ i, kernel0 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel0_0
  · exact kernel0_1
  · exact kernel0_2
  · exact kernel0_3
  · exact kernel0_4
  · exact kernel0_5
  · exact kernel0_6
  · exact kernel0_7
  · exact kernel0_8
  · exact kernel0_9
  · exact kernel0_10
  · exact kernel0_11
  · exact kernel0_12
  · exact kernel0_13
  · exact kernel0_14
  · exact kernel0_15
  · exact kernel0_16
  · exact kernel0_17
  · exact kernel0_18
  · exact kernel0_19
  · exact kernel0_20
  · exact kernel0_21

theorem residual0 : Defect 0 Data.rawTable0 ∧ Null 0 Data.rawTable0 :=
  Columns.certify 0 Data.rawTable0 cache0 all_eq0 all_pivot0 all_kernel0

end Sic4.Anchor.Pivots
