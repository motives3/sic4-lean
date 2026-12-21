import Sic4.AnchorSegments
import Sic4.AnchorRawTable9
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed9 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 9 Data.rawTable9 i
    (p.number, p.mass))

private def cache9 (i : Fin 68) : Column :=
  let v := packed9.getD i.val (0,0)
  ⟨v.1,v.2⟩

private def eq9 (i : Fin 68) : Prop :=
  cache9 i = first 9 Data.rawTable9 i

private instance (i) : Decidable (eq9 i) := by unfold eq9; infer_instance

private theorem eq9_0 : part eq9 0 := by decide +kernel
private theorem eq9_1 : part eq9 1 := by decide +kernel
private theorem eq9_2 : part eq9 2 := by decide +kernel
private theorem eq9_3 : part eq9 3 := by decide +kernel
private theorem eq9_4 : part eq9 4 := by decide +kernel
private theorem eq9_5 : part eq9 5 := by decide +kernel
private theorem eq9_6 : part eq9 6 := by decide +kernel
private theorem eq9_7 : part eq9 7 := by decide +kernel
private theorem eq9_8 : part eq9 8 := by decide +kernel

private theorem all_eq9 : ∀ i, eq9 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact eq9_0
  · exact eq9_1
  · exact eq9_2
  · exact eq9_3
  · exact eq9_4
  · exact eq9_5
  · exact eq9_6
  · exact eq9_7
  · exact eq9_8

private def pivot9 (i : Fin 58) : Prop :=
  (rank 9:ℤ) * Columns.norm (rank 9) (leftCols (checked 9).pivot cache9 i) ≤ 2^444

private instance (i) : Decidable (pivot9 i) := by unfold pivot9; infer_instance

private theorem pivot9_0 : part pivot9 0 := by decide +kernel
private theorem pivot9_1 : part pivot9 1 := by decide +kernel
private theorem pivot9_2 : part pivot9 2 := by decide +kernel
private theorem pivot9_3 : part pivot9 3 := by decide +kernel
private theorem pivot9_4 : part pivot9 4 := by decide +kernel
private theorem pivot9_5 : part pivot9 5 := by decide +kernel
private theorem pivot9_6 : part pivot9 6 := by decide +kernel
private theorem pivot9_7 : part pivot9 7 := by decide +kernel

private theorem all_pivot9 : ∀ i, pivot9 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact pivot9_0
  · exact pivot9_1
  · exact pivot9_2
  · exact pivot9_3
  · exact pivot9_4
  · exact pivot9_5
  · exact pivot9_6
  · exact pivot9_7

private def kernel9 (i : Fin 10) : Prop :=
  (extra 9:ℤ) * Columns.norm (rank 9) (rightCols (Y 9) cache9 i) ≤ 2^474

private instance (i) : Decidable (kernel9 i) := by unfold kernel9; infer_instance

private theorem kernel9_0 : part kernel9 0 := by decide +kernel
private theorem kernel9_1 : part kernel9 1 := by decide +kernel

private theorem all_kernel9 : ∀ i, kernel9 i := by
  apply all_parts
  intro j
  fin_cases j
  · exact kernel9_0
  · exact kernel9_1

theorem residual9 : Defect 9 Data.rawTable9 ∧ Null 9 Data.rawTable9 :=
  Columns.certify 9 Data.rawTable9 cache9 all_eq9 all_pivot9 all_kernel9

end Sic4.Anchor.Pivots
