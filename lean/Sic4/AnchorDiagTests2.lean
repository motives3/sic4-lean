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

theorem testRow35 : part (fun a : J => good (line aRow bCol a)) 35 := by decide +kernel
theorem testRow36 : part (fun a : J => good (line aRow bCol a)) 36 := by decide +kernel
theorem testRow37 : part (fun a : J => good (line aRow bCol a)) 37 := by decide +kernel
theorem testRow38 : part (fun a : J => good (line aRow bCol a)) 38 := by decide +kernel
theorem testRow39 : part (fun a : J => good (line aRow bCol a)) 39 := by decide +kernel
theorem testRow40 : part (fun a : J => good (line aRow bCol a)) 40 := by decide +kernel
theorem testRow41 : part (fun a : J => good (line aRow bCol a)) 41 := by decide +kernel
theorem testRow42 : part (fun a : J => good (line aRow bCol a)) 42 := by decide +kernel
theorem testRow43 : part (fun a : J => good (line aRow bCol a)) 43 := by decide +kernel
theorem testRow44 : part (fun a : J => good (line aRow bCol a)) 44 := by decide +kernel
theorem testRow45 : part (fun a : J => good (line aRow bCol a)) 45 := by decide +kernel
theorem testRow46 : part (fun a : J => good (line aRow bCol a)) 46 := by decide +kernel
theorem testRow47 : part (fun a : J => good (line aRow bCol a)) 47 := by decide +kernel
theorem testRow48 : part (fun a : J => good (line aRow bCol a)) 48 := by decide +kernel
theorem testRow49 : part (fun a : J => good (line aRow bCol a)) 49 := by decide +kernel
theorem testRow50 : part (fun a : J => good (line aRow bCol a)) 50 := by decide +kernel
theorem testRow51 : part (fun a : J => good (line aRow bCol a)) 51 := by decide +kernel
theorem testRow52 : part (fun a : J => good (line aRow bCol a)) 52 := by decide +kernel
theorem testRow53 : part (fun a : J => good (line aRow bCol a)) 53 := by decide +kernel
theorem testRow54 : part (fun a : J => good (line aRow bCol a)) 54 := by decide +kernel
theorem testRow55 : part (fun a : J => good (line aRow bCol a)) 55 := by decide +kernel
theorem testRow56 : part (fun a : J => good (line aRow bCol a)) 56 := by decide +kernel
theorem testRow57 : part (fun a : J => good (line aRow bCol a)) 57 := by decide +kernel
theorem testRow58 : part (fun a : J => good (line aRow bCol a)) 58 := by decide +kernel
theorem testRow59 : part (fun a : J => good (line aRow bCol a)) 59 := by decide +kernel
theorem testRow60 : part (fun a : J => good (line aRow bCol a)) 60 := by decide +kernel
theorem testRow61 : part (fun a : J => good (line aRow bCol a)) 61 := by decide +kernel
theorem testRow62 : part (fun a : J => good (line aRow bCol a)) 62 := by decide +kernel
theorem testRow63 : part (fun a : J => good (line aRow bCol a)) 63 := by decide +kernel
theorem testRow64 : part (fun a : J => good (line aRow bCol a)) 64 := by decide +kernel
theorem testRow65 : part (fun a : J => good (line aRow bCol a)) 65 := by decide +kernel
theorem testRow66 : part (fun a : J => good (line aRow bCol a)) 66 := by decide +kernel
theorem testRow67 : part (fun a : J => good (line aRow bCol a)) 67 := by decide +kernel

end Sic4.Anchor.Diag.Test
