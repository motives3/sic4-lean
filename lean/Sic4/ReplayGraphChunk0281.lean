import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 290113 through 291136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval290112 : Range fixed 290112 128 := verified_hot (by decide +kernel)
private theorem interval290240 : Range fixed 290240 128 := verified_hot (by decide +kernel)
private theorem interval290368 : Range fixed 290368 128 := verified_hot (by decide +kernel)
private theorem interval290496 : Range fixed 290496 128 := verified_hot (by decide +kernel)
private theorem interval290624 : Range fixed 290624 128 := verified_hot (by decide +kernel)
private theorem interval290752 : Range fixed 290752 128 := verified_hot (by decide +kernel)
private theorem interval290880 : Range fixed 290880 128 := verified_hot (by decide +kernel)
private theorem interval291008 : Range fixed 291008 128 := verified_hot (by decide +kernel)

theorem page281 : Range fixed 290112 1024 :=
  (((interval290112.append interval290240).append (interval290368.append interval290496)).append ((interval290624.append interval290752).append (interval290880.append interval291008)))

end Sic4.Anchor.Replay.GraphTrace
