import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1044801 through 1045824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1044800 : Range fixed 1044800 128 := verified_hot (by decide +kernel)
private theorem interval1044928 : Range fixed 1044928 128 := verified_hot (by decide +kernel)
private theorem interval1045056 : Range fixed 1045056 128 := verified_hot (by decide +kernel)
private theorem interval1045184 : Range fixed 1045184 128 := verified_hot (by decide +kernel)
private theorem interval1045312 : Range fixed 1045312 128 := verified_hot (by decide +kernel)
private theorem interval1045440 : Range fixed 1045440 128 := verified_hot (by decide +kernel)
private theorem interval1045568 : Range fixed 1045568 128 := verified_hot (by decide +kernel)
private theorem interval1045696 : Range fixed 1045696 128 := verified_hot (by decide +kernel)

theorem page1018 : Range fixed 1044800 1024 :=
  (((interval1044800.append interval1044928).append (interval1045056.append interval1045184)).append ((interval1045312.append interval1045440).append (interval1045568.append interval1045696)))

end Sic4.Anchor.Replay.GraphTrace
