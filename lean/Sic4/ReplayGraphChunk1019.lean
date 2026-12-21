import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1045825 through 1046848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1045824 : Range fixed 1045824 128 := verified_hot (by decide +kernel)
private theorem interval1045952 : Range fixed 1045952 128 := verified_hot (by decide +kernel)
private theorem interval1046080 : Range fixed 1046080 128 := verified_hot (by decide +kernel)
private theorem interval1046208 : Range fixed 1046208 128 := verified_hot (by decide +kernel)
private theorem interval1046336 : Range fixed 1046336 128 := verified_hot (by decide +kernel)
private theorem interval1046464 : Range fixed 1046464 128 := verified_hot (by decide +kernel)
private theorem interval1046592 : Range fixed 1046592 128 := verified_hot (by decide +kernel)
private theorem interval1046720 : Range fixed 1046720 128 := verified_hot (by decide +kernel)

theorem page1019 : Range fixed 1045824 1024 :=
  (((interval1045824.append interval1045952).append (interval1046080.append interval1046208)).append ((interval1046336.append interval1046464).append (interval1046592.append interval1046720)))

end Sic4.Anchor.Replay.GraphTrace
