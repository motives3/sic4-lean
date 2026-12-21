import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 822593 through 823616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval822592 : Range fixed 822592 128 := verified_hot (by decide +kernel)
private theorem interval822720 : Range fixed 822720 128 := verified_hot (by decide +kernel)
private theorem interval822848 : Range fixed 822848 128 := verified_hot (by decide +kernel)
private theorem interval822976 : Range fixed 822976 128 := verified_hot (by decide +kernel)
private theorem interval823104 : Range fixed 823104 128 := verified_hot (by decide +kernel)
private theorem interval823232 : Range fixed 823232 128 := verified_hot (by decide +kernel)
private theorem interval823360 : Range fixed 823360 128 := verified_hot (by decide +kernel)
private theorem interval823488 : Range fixed 823488 128 := verified_hot (by decide +kernel)

theorem page801 : Range fixed 822592 1024 :=
  (((interval822592.append interval822720).append (interval822848.append interval822976)).append ((interval823104.append interval823232).append (interval823360.append interval823488)))

end Sic4.Anchor.Replay.GraphTrace
