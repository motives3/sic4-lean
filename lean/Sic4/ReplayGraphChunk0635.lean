import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 652609 through 653632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval652608 : Range fixed 652608 128 := verified_hot (by decide +kernel)
private theorem interval652736 : Range fixed 652736 128 := verified_hot (by decide +kernel)
private theorem interval652864 : Range fixed 652864 128 := verified_hot (by decide +kernel)
private theorem interval652992 : Range fixed 652992 128 := verified_hot (by decide +kernel)
private theorem interval653120 : Range fixed 653120 128 := verified_hot (by decide +kernel)
private theorem interval653248 : Range fixed 653248 128 := verified_hot (by decide +kernel)
private theorem interval653376 : Range fixed 653376 128 := verified_hot (by decide +kernel)
private theorem interval653504 : Range fixed 653504 128 := verified_hot (by decide +kernel)

theorem page635 : Range fixed 652608 1024 :=
  (((interval652608.append interval652736).append (interval652864.append interval652992)).append ((interval653120.append interval653248).append (interval653376.append interval653504)))

end Sic4.Anchor.Replay.GraphTrace
