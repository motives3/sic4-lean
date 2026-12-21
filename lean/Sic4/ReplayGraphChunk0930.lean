import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 954689 through 955712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval954688 : Range fixed 954688 128 := verified_hot (by decide +kernel)
private theorem interval954816 : Range fixed 954816 128 := verified_hot (by decide +kernel)
private theorem interval954944 : Range fixed 954944 128 := verified_hot (by decide +kernel)
private theorem interval955072 : Range fixed 955072 128 := verified_hot (by decide +kernel)
private theorem interval955200 : Range fixed 955200 128 := verified_hot (by decide +kernel)
private theorem interval955328 : Range fixed 955328 128 := verified_hot (by decide +kernel)
private theorem interval955456 : Range fixed 955456 128 := verified_hot (by decide +kernel)
private theorem interval955584 : Range fixed 955584 128 := verified_hot (by decide +kernel)

theorem page930 : Range fixed 954688 1024 :=
  (((interval954688.append interval954816).append (interval954944.append interval955072)).append ((interval955200.append interval955328).append (interval955456.append interval955584)))

end Sic4.Anchor.Replay.GraphTrace
