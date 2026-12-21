import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 121153 through 122176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval121152 : Range fixed 121152 128 := verified_hot (by decide +kernel)
private theorem interval121280 : Range fixed 121280 128 := verified_hot (by decide +kernel)
private theorem interval121408 : Range fixed 121408 128 := verified_hot (by decide +kernel)
private theorem interval121536 : Range fixed 121536 128 := verified_hot (by decide +kernel)
private theorem interval121664 : Range fixed 121664 128 := verified_hot (by decide +kernel)
private theorem interval121792 : Range fixed 121792 128 := verified_hot (by decide +kernel)
private theorem interval121920 : Range fixed 121920 128 := verified_hot (by decide +kernel)
private theorem interval122048 : Range fixed 122048 128 := verified_hot (by decide +kernel)

theorem page116 : Range fixed 121152 1024 :=
  (((interval121152.append interval121280).append (interval121408.append interval121536)).append ((interval121664.append interval121792).append (interval121920.append interval122048)))

end Sic4.Anchor.Replay.GraphTrace
