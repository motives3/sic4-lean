import Sic4.AnchorDiagProduct
import Sic4.AnchorDiagDigitsDataA
import Sic4.AnchorDiagDigitsDataB

/-! Mask checks for the integer product of the proposed left inverse
and the 637 diagonal rows, with all coordinates checked together. -/
namespace Sic4.Anchor.Diag.Test

open DiagDigits Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

theorem testRow0 : part (fun a : J => good (line aRow bCol a)) 0 := by decide +kernel
theorem testRow1 : part (fun a : J => good (line aRow bCol a)) 1 := by decide +kernel

end Sic4.Anchor.Diag.Test
