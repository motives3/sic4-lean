import Sic4.AnchorColumnTest
import Sic4.AnchorRawTable10
import Mathlib.Tactic.Eval

/-! The cache reduces duplicated evaluation. The kernel checks each
cached value against the matrix product before it is used. -/
namespace Sic4.Anchor.Pivots
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def packed10 : List (ℤ × ℤ) := eval% (List.ofFn fun i =>
    let p := first 10 Data.rawTable10 i
    (p.number, p.mass))

private def cache10 (i : Fin 51) : Column :=
  let v := packed10.getD i.val (0,0)
  ⟨v.1,v.2⟩

private theorem eq10 : ∀ i, cache10 i = first 10 Data.rawTable10 i := by
  decide +kernel

theorem residual10 : Defect 10 Data.rawTable10 ∧ Null 10 Data.rawTable10 := by
  apply Columns.certify 10 Data.rawTable10 cache10 eq10
  · decide +kernel
  · decide +kernel

end Sic4.Anchor.Pivots
