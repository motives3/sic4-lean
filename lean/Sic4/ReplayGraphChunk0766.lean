import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 786753 through 787776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval786752 : Range fixed 786752 128 := verified_hot (by decide +kernel)
private theorem interval786880 : Range fixed 786880 128 := verified_hot (by decide +kernel)
private theorem interval787008 : Range fixed 787008 128 := verified_hot (by decide +kernel)
private theorem interval787136 : Range fixed 787136 128 := verified_hot (by decide +kernel)
private theorem interval787264 : Range fixed 787264 128 := verified_hot (by decide +kernel)
private theorem interval787392 : Range fixed 787392 128 := verified_hot (by decide +kernel)
private theorem interval787520 : Range fixed 787520 128 := verified_hot (by decide +kernel)
private theorem interval787648 : Range fixed 787648 128 := verified_hot (by decide +kernel)

theorem page766 : Range fixed 786752 1024 :=
  (((interval786752.append interval786880).append (interval787008.append interval787136)).append ((interval787264.append interval787392).append (interval787520.append interval787648)))

end Sic4.Anchor.Replay.GraphTrace
