import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 133441 through 134464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval133440 : Range fixed 133440 128 := verified_hot (by decide +kernel)
private theorem interval133568 : Range fixed 133568 128 := verified_hot (by decide +kernel)
private theorem interval133696 : Range fixed 133696 128 := verified_hot (by decide +kernel)
private theorem interval133824 : Range fixed 133824 128 := verified_hot (by decide +kernel)
private theorem interval133952 : Range fixed 133952 128 := verified_hot (by decide +kernel)
private theorem interval134080 : Range fixed 134080 128 := verified_hot (by decide +kernel)
private theorem interval134208 : Range fixed 134208 128 := verified_hot (by decide +kernel)
private theorem interval134336 : Range fixed 134336 128 := verified_hot (by decide +kernel)

theorem page128 : Range fixed 133440 1024 :=
  (((interval133440.append interval133568).append (interval133696.append interval133824)).append ((interval133952.append interval134080).append (interval134208.append interval134336)))

end Sic4.Anchor.Replay.GraphTrace
