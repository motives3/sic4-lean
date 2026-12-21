import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 134465 through 135488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval134464 : Range fixed 134464 128 := verified_hot (by decide +kernel)
private theorem interval134592 : Range fixed 134592 128 := verified_hot (by decide +kernel)
private theorem interval134720 : Range fixed 134720 128 := verified_hot (by decide +kernel)
private theorem interval134848 : Range fixed 134848 128 := verified_hot (by decide +kernel)
private theorem interval134976 : Range fixed 134976 128 := verified_hot (by decide +kernel)
private theorem interval135104 : Range fixed 135104 128 := verified_hot (by decide +kernel)
private theorem interval135232 : Range fixed 135232 128 := verified_hot (by decide +kernel)
private theorem interval135360 : Range fixed 135360 128 := verified_hot (by decide +kernel)

theorem page129 : Range fixed 134464 1024 :=
  (((interval134464.append interval134592).append (interval134720.append interval134848)).append ((interval134976.append interval135104).append (interval135232.append interval135360)))

end Sic4.Anchor.Replay.GraphTrace
