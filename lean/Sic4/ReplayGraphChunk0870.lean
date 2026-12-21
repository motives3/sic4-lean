import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 893249 through 894272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval893248 : Range fixed 893248 128 := verified_hot (by decide +kernel)
private theorem interval893376 : Range fixed 893376 128 := verified_hot (by decide +kernel)
private theorem interval893504 : Range fixed 893504 128 := verified_hot (by decide +kernel)
private theorem interval893632 : Range fixed 893632 128 := verified_hot (by decide +kernel)
private theorem interval893760 : Range fixed 893760 128 := verified_hot (by decide +kernel)
private theorem interval893888 : Range fixed 893888 128 := verified_hot (by decide +kernel)
private theorem interval894016 : Range fixed 894016 128 := verified_hot (by decide +kernel)
private theorem interval894144 : Range fixed 894144 128 := verified_hot (by decide +kernel)

theorem page870 : Range fixed 893248 1024 :=
  (((interval893248.append interval893376).append (interval893504.append interval893632)).append ((interval893760.append interval893888).append (interval894016.append interval894144)))

end Sic4.Anchor.Replay.GraphTrace
