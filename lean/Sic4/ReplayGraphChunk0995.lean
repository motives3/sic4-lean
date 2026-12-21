import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1021249 through 1022272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1021248 : Range fixed 1021248 128 := verified_hot (by decide +kernel)
private theorem interval1021376 : Range fixed 1021376 128 := verified_hot (by decide +kernel)
private theorem interval1021504 : Range fixed 1021504 128 := verified_hot (by decide +kernel)
private theorem interval1021632 : Range fixed 1021632 128 := verified_hot (by decide +kernel)
private theorem interval1021760 : Range fixed 1021760 128 := verified_hot (by decide +kernel)
private theorem interval1021888 : Range fixed 1021888 128 := verified_hot (by decide +kernel)
private theorem interval1022016 : Range fixed 1022016 128 := verified_hot (by decide +kernel)
private theorem interval1022144 : Range fixed 1022144 128 := verified_hot (by decide +kernel)

theorem page995 : Range fixed 1021248 1024 :=
  (((interval1021248.append interval1021376).append (interval1021504.append interval1021632)).append ((interval1021760.append interval1021888).append (interval1022016.append interval1022144)))

end Sic4.Anchor.Replay.GraphTrace
