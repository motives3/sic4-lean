import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1062209 through 1063232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1062208 : Range fixed 1062208 128 := verified_hot (by decide +kernel)
private theorem interval1062336 : Range fixed 1062336 128 := verified_hot (by decide +kernel)
private theorem interval1062464 : Range fixed 1062464 128 := verified_hot (by decide +kernel)
private theorem interval1062592 : Range fixed 1062592 128 := verified_hot (by decide +kernel)
private theorem interval1062720 : Range fixed 1062720 128 := verified_hot (by decide +kernel)
private theorem interval1062848 : Range fixed 1062848 128 := verified_hot (by decide +kernel)
private theorem interval1062976 : Range fixed 1062976 128 := verified_hot (by decide +kernel)
private theorem interval1063104 : Range fixed 1063104 128 := verified_hot (by decide +kernel)

theorem page1035 : Range fixed 1062208 1024 :=
  (((interval1062208.append interval1062336).append (interval1062464.append interval1062592)).append ((interval1062720.append interval1062848).append (interval1062976.append interval1063104)))

end Sic4.Anchor.Replay.GraphTrace
