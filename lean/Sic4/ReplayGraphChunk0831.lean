import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 853313 through 854336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval853312 : Range fixed 853312 128 := verified_hot (by decide +kernel)
private theorem interval853440 : Range fixed 853440 128 := verified_hot (by decide +kernel)
private theorem interval853568 : Range fixed 853568 128 := verified_hot (by decide +kernel)
private theorem interval853696 : Range fixed 853696 128 := verified_hot (by decide +kernel)
private theorem interval853824 : Range fixed 853824 128 := verified_hot (by decide +kernel)
private theorem interval853952 : Range fixed 853952 128 := verified_hot (by decide +kernel)
private theorem interval854080 : Range fixed 854080 128 := verified_hot (by decide +kernel)
private theorem interval854208 : Range fixed 854208 128 := verified_hot (by decide +kernel)

theorem page831 : Range fixed 853312 1024 :=
  (((interval853312.append interval853440).append (interval853568.append interval853696)).append ((interval853824.append interval853952).append (interval854080.append interval854208)))

end Sic4.Anchor.Replay.GraphTrace
