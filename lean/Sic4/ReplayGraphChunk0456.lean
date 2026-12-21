import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 469313 through 470336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval469312 : Range fixed 469312 128 := verified_hot (by decide +kernel)
private theorem interval469440 : Range fixed 469440 128 := verified_hot (by decide +kernel)
private theorem interval469568 : Range fixed 469568 128 := verified_hot (by decide +kernel)
private theorem interval469696 : Range fixed 469696 128 := verified_hot (by decide +kernel)
private theorem interval469824 : Range fixed 469824 128 := verified_hot (by decide +kernel)
private theorem interval469952 : Range fixed 469952 128 := verified_hot (by decide +kernel)
private theorem interval470080 : Range fixed 470080 128 := verified_hot (by decide +kernel)
private theorem interval470208 : Range fixed 470208 128 := verified_hot (by decide +kernel)

theorem page456 : Range fixed 469312 1024 :=
  (((interval469312.append interval469440).append (interval469568.append interval469696)).append ((interval469824.append interval469952).append (interval470080.append interval470208)))

end Sic4.Anchor.Replay.GraphTrace
