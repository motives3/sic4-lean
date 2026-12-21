import Sic4.AnchorDiagTests0
import Sic4.AnchorDiagTests1
import Sic4.AnchorDiagTests2
import Sic4.AnchorDiagEstimates

namespace Sic4.Anchor.DiagDigits

open Diag.Test Columns
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

theorem row_good (a : Fin 539) : good (line aRow bCol a) := by
  refine all_parts (fun k : J => good (line aRow bCol k)) ?_ a
  intro j
  fin_cases j
  · exact testRow0
  · exact testRow1
  · exact testRow2
  · exact testRow3
  · exact testRow4
  · exact testRow5
  · exact testRow6
  · exact testRow7
  · exact testRow8
  · exact testRow9
  · exact testRow10
  · exact testRow11
  · exact testRow12
  · exact testRow13
  · exact testRow14
  · exact testRow15
  · exact testRow16
  · exact testRow17
  · exact testRow18
  · exact testRow19
  · exact testRow20
  · exact testRow21
  · exact testRow22
  · exact testRow23
  · exact testRow24
  · exact testRow25
  · exact testRow26
  · exact testRow27
  · exact testRow28
  · exact testRow29
  · exact testRow30
  · exact testRow31
  · exact testRow32
  · exact testRow33
  · exact testRow34
  · exact testRow35
  · exact testRow36
  · exact testRow37
  · exact testRow38
  · exact testRow39
  · exact testRow40
  · exact testRow41
  · exact testRow42
  · exact testRow43
  · exact testRow44
  · exact testRow45
  · exact testRow46
  · exact testRow47
  · exact testRow48
  · exact testRow49
  · exact testRow50
  · exact testRow51
  · exact testRow52
  · exact testRow53
  · exact testRow54
  · exact testRow55
  · exact testRow56
  · exact testRow57
  · exact testRow58
  · exact testRow59
  · exact testRow60
  · exact testRow61
  · exact testRow62
  · exact testRow63
  · exact testRow64
  · exact testRow65
  · exact testRow66
  · exact testRow67

theorem left_residual (u : ∀ i, aRow i < 2^(96*539))
    (ha : ∀ i a, |A i a| ≤ 2^38) (hb : ∀ a i, |B a i| ≤ 2^40) :
    (∑ a, ∑ b, ((∑ i, inverse a i * measurement i b) -
      if a=b then (1:ℝ) else 0)^2) ≤ (1/8)^2 := by
  apply residual
  exact shrink aRow bCol u ha (fun i a => hb a i) row_good

end Sic4.Anchor.DiagDigits
