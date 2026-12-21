import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 850241 through 851264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval850240 : Range fixed 850240 128 := verified_hot (by decide +kernel)
private theorem interval850368 : Range fixed 850368 128 := verified_hot (by decide +kernel)
private theorem interval850496 : Range fixed 850496 128 := verified_hot (by decide +kernel)
private theorem interval850624 : Range fixed 850624 128 := verified_hot (by decide +kernel)
private theorem interval850752 : Range fixed 850752 128 := verified_hot (by decide +kernel)
private theorem interval850880 : Range fixed 850880 128 := verified_hot (by decide +kernel)
private theorem interval851008 : Range fixed 851008 128 := verified_hot (by decide +kernel)
private theorem interval851136 : Range fixed 851136 128 := verified_hot (by decide +kernel)

theorem page828 : Range fixed 850240 1024 :=
  (((interval850240.append interval850368).append (interval850496.append interval850624)).append ((interval850752.append interval850880).append (interval851008.append interval851136)))

end Sic4.Anchor.Replay.GraphTrace
