import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 304449 through 305472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval304448 : Range fixed 304448 128 := verified_hot (by decide +kernel)
private theorem interval304576 : Range fixed 304576 128 := verified_hot (by decide +kernel)
private theorem interval304704 : Range fixed 304704 128 := verified_hot (by decide +kernel)
private theorem interval304832 : Range fixed 304832 128 := verified_hot (by decide +kernel)
private theorem interval304960 : Range fixed 304960 128 := verified_hot (by decide +kernel)
private theorem interval305088 : Range fixed 305088 128 := verified_hot (by decide +kernel)
private theorem interval305216 : Range fixed 305216 128 := verified_hot (by decide +kernel)
private theorem interval305344 : Range fixed 305344 128 := verified_hot (by decide +kernel)

theorem page295 : Range fixed 304448 1024 :=
  (((interval304448.append interval304576).append (interval304704.append interval304832)).append ((interval304960.append interval305088).append (interval305216.append interval305344)))

end Sic4.Anchor.Replay.GraphTrace
