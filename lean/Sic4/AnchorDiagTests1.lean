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

theorem testRow2 : part (fun a : J => good (line aRow bCol a)) 2 := by decide +kernel
theorem testRow3 : part (fun a : J => good (line aRow bCol a)) 3 := by decide +kernel
theorem testRow4 : part (fun a : J => good (line aRow bCol a)) 4 := by decide +kernel
theorem testRow5 : part (fun a : J => good (line aRow bCol a)) 5 := by decide +kernel
theorem testRow6 : part (fun a : J => good (line aRow bCol a)) 6 := by decide +kernel
theorem testRow7 : part (fun a : J => good (line aRow bCol a)) 7 := by decide +kernel
theorem testRow8 : part (fun a : J => good (line aRow bCol a)) 8 := by decide +kernel
theorem testRow9 : part (fun a : J => good (line aRow bCol a)) 9 := by decide +kernel
theorem testRow10 : part (fun a : J => good (line aRow bCol a)) 10 := by decide +kernel
theorem testRow11 : part (fun a : J => good (line aRow bCol a)) 11 := by decide +kernel
theorem testRow12 : part (fun a : J => good (line aRow bCol a)) 12 := by decide +kernel
theorem testRow13 : part (fun a : J => good (line aRow bCol a)) 13 := by decide +kernel
theorem testRow14 : part (fun a : J => good (line aRow bCol a)) 14 := by decide +kernel
theorem testRow15 : part (fun a : J => good (line aRow bCol a)) 15 := by decide +kernel
theorem testRow16 : part (fun a : J => good (line aRow bCol a)) 16 := by decide +kernel
theorem testRow17 : part (fun a : J => good (line aRow bCol a)) 17 := by decide +kernel
theorem testRow18 : part (fun a : J => good (line aRow bCol a)) 18 := by decide +kernel
theorem testRow19 : part (fun a : J => good (line aRow bCol a)) 19 := by decide +kernel
theorem testRow20 : part (fun a : J => good (line aRow bCol a)) 20 := by decide +kernel
theorem testRow21 : part (fun a : J => good (line aRow bCol a)) 21 := by decide +kernel
theorem testRow22 : part (fun a : J => good (line aRow bCol a)) 22 := by decide +kernel
theorem testRow23 : part (fun a : J => good (line aRow bCol a)) 23 := by decide +kernel
theorem testRow24 : part (fun a : J => good (line aRow bCol a)) 24 := by decide +kernel
theorem testRow25 : part (fun a : J => good (line aRow bCol a)) 25 := by decide +kernel
theorem testRow26 : part (fun a : J => good (line aRow bCol a)) 26 := by decide +kernel
theorem testRow27 : part (fun a : J => good (line aRow bCol a)) 27 := by decide +kernel
theorem testRow28 : part (fun a : J => good (line aRow bCol a)) 28 := by decide +kernel
theorem testRow29 : part (fun a : J => good (line aRow bCol a)) 29 := by decide +kernel
theorem testRow30 : part (fun a : J => good (line aRow bCol a)) 30 := by decide +kernel
theorem testRow31 : part (fun a : J => good (line aRow bCol a)) 31 := by decide +kernel
theorem testRow32 : part (fun a : J => good (line aRow bCol a)) 32 := by decide +kernel
theorem testRow33 : part (fun a : J => good (line aRow bCol a)) 33 := by decide +kernel
theorem testRow34 : part (fun a : J => good (line aRow bCol a)) 34 := by decide +kernel

end Sic4.Anchor.Diag.Test
