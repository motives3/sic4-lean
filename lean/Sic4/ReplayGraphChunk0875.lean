import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 898369 through 899392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval898368 : Range fixed 898368 128 := verified_hot (by decide +kernel)
private theorem interval898496 : Range fixed 898496 128 := verified_hot (by decide +kernel)
private theorem interval898624 : Range fixed 898624 128 := verified_hot (by decide +kernel)
private theorem interval898752 : Range fixed 898752 128 := verified_hot (by decide +kernel)
private theorem interval898880 : Range fixed 898880 128 := verified_hot (by decide +kernel)
private theorem interval899008 : Range fixed 899008 128 := verified_hot (by decide +kernel)
private theorem interval899136 : Range fixed 899136 128 := verified_hot (by decide +kernel)
private theorem interval899264 : Range fixed 899264 128 := verified_hot (by decide +kernel)

theorem page875 : Range fixed 898368 1024 :=
  (((interval898368.append interval898496).append (interval898624.append interval898752)).append ((interval898880.append interval899008).append (interval899136.append interval899264)))

end Sic4.Anchor.Replay.GraphTrace
