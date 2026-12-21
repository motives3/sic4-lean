import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 658753 through 659776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval658752 : Range fixed 658752 128 := verified_hot (by decide +kernel)
private theorem interval658880 : Range fixed 658880 128 := verified_hot (by decide +kernel)
private theorem interval659008 : Range fixed 659008 128 := verified_hot (by decide +kernel)
private theorem interval659136 : Range fixed 659136 128 := verified_hot (by decide +kernel)
private theorem interval659264 : Range fixed 659264 128 := verified_hot (by decide +kernel)
private theorem interval659392 : Range fixed 659392 128 := verified_hot (by decide +kernel)
private theorem interval659520 : Range fixed 659520 128 := verified_hot (by decide +kernel)
private theorem interval659648 : Range fixed 659648 128 := verified_hot (by decide +kernel)

theorem page641 : Range fixed 658752 1024 :=
  (((interval658752.append interval658880).append (interval659008.append interval659136)).append ((interval659264.append interval659392).append (interval659520.append interval659648)))

end Sic4.Anchor.Replay.GraphTrace
