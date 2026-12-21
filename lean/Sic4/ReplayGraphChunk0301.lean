import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 310593 through 311616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval310592 : Range fixed 310592 128 := verified_hot (by decide +kernel)
private theorem interval310720 : Range fixed 310720 128 := verified_hot (by decide +kernel)
private theorem interval310848 : Range fixed 310848 128 := verified_hot (by decide +kernel)
private theorem interval310976 : Range fixed 310976 128 := verified_hot (by decide +kernel)
private theorem interval311104 : Range fixed 311104 128 := verified_hot (by decide +kernel)
private theorem interval311232 : Range fixed 311232 128 := verified_hot (by decide +kernel)
private theorem interval311360 : Range fixed 311360 128 := verified_hot (by decide +kernel)
private theorem interval311488 : Range fixed 311488 128 := verified_hot (by decide +kernel)

theorem page301 : Range fixed 310592 1024 :=
  (((interval310592.append interval310720).append (interval310848.append interval310976)).append ((interval311104.append interval311232).append (interval311360.append interval311488)))

end Sic4.Anchor.Replay.GraphTrace
