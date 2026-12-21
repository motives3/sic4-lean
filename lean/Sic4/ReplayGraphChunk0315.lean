import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 324929 through 325952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval324928 : Range fixed 324928 128 := verified_hot (by decide +kernel)
private theorem interval325056 : Range fixed 325056 128 := verified_hot (by decide +kernel)
private theorem interval325184 : Range fixed 325184 128 := verified_hot (by decide +kernel)
private theorem interval325312 : Range fixed 325312 128 := verified_hot (by decide +kernel)
private theorem interval325440 : Range fixed 325440 128 := verified_hot (by decide +kernel)
private theorem interval325568 : Range fixed 325568 128 := verified_hot (by decide +kernel)
private theorem interval325696 : Range fixed 325696 128 := verified_hot (by decide +kernel)
private theorem interval325824 : Range fixed 325824 128 := verified_hot (by decide +kernel)

theorem page315 : Range fixed 324928 1024 :=
  (((interval324928.append interval325056).append (interval325184.append interval325312)).append ((interval325440.append interval325568).append (interval325696.append interval325824)))

end Sic4.Anchor.Replay.GraphTrace
