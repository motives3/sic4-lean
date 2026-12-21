import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 34113 through 35136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval34112 : Range fixed 34112 128 := verified_hot (by decide +kernel)
private theorem interval34240 : Range fixed 34240 128 := verified_hot (by decide +kernel)
private theorem interval34368 : Range fixed 34368 128 := verified_hot (by decide +kernel)
private theorem interval34496 : Range fixed 34496 128 := verified_hot (by decide +kernel)
private theorem interval34624 : Range fixed 34624 128 := verified_hot (by decide +kernel)
private theorem interval34752 : Range fixed 34752 128 := verified_hot (by decide +kernel)
private theorem interval34880 : Range fixed 34880 128 := verified_hot (by decide +kernel)
private theorem interval35008 : Range fixed 35008 128 := verified_hot (by decide +kernel)

theorem page31 : Range fixed 34112 1024 :=
  (((interval34112.append interval34240).append (interval34368.append interval34496)).append ((interval34624.append interval34752).append (interval34880.append interval35008)))

end Sic4.Anchor.Replay.GraphTrace
