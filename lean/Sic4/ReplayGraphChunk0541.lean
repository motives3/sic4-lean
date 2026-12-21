import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 556353 through 557376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval556352 : Range fixed 556352 128 := verified_hot (by decide +kernel)
private theorem interval556480 : Range fixed 556480 128 := verified_hot (by decide +kernel)
private theorem interval556608 : Range fixed 556608 128 := verified_hot (by decide +kernel)
private theorem interval556736 : Range fixed 556736 128 := verified_hot (by decide +kernel)
private theorem interval556864 : Range fixed 556864 128 := verified_hot (by decide +kernel)
private theorem interval556992 : Range fixed 556992 128 := verified_hot (by decide +kernel)
private theorem interval557120 : Range fixed 557120 128 := verified_hot (by decide +kernel)
private theorem interval557248 : Range fixed 557248 128 := verified_hot (by decide +kernel)

theorem page541 : Range fixed 556352 1024 :=
  (((interval556352.append interval556480).append (interval556608.append interval556736)).append ((interval556864.append interval556992).append (interval557120.append interval557248)))

end Sic4.Anchor.Replay.GraphTrace
