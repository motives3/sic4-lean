import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 18753 through 19776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval18752 : Range fixed 18752 128 := verified_hot (by decide +kernel)
private theorem interval18880 : Range fixed 18880 128 := verified_hot (by decide +kernel)
private theorem interval19008 : Range fixed 19008 128 := verified_hot (by decide +kernel)
private theorem interval19136 : Range fixed 19136 128 := verified_hot (by decide +kernel)
private theorem interval19264 : Range fixed 19264 128 := verified_hot (by decide +kernel)
private theorem interval19392 : Range fixed 19392 128 := verified_hot (by decide +kernel)
private theorem interval19520 : Range fixed 19520 128 := verified_hot (by decide +kernel)
private theorem interval19648 : Range fixed 19648 128 := verified_hot (by decide +kernel)

theorem page16 : Range fixed 18752 1024 :=
  (((interval18752.append interval18880).append (interval19008.append interval19136)).append ((interval19264.append interval19392).append (interval19520.append interval19648)))

end Sic4.Anchor.Replay.GraphTrace
