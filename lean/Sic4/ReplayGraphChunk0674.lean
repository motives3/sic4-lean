import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 692545 through 693568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval692544 : Range fixed 692544 128 := verified_hot (by decide +kernel)
private theorem interval692672 : Range fixed 692672 128 := verified_hot (by decide +kernel)
private theorem interval692800 : Range fixed 692800 128 := verified_hot (by decide +kernel)
private theorem interval692928 : Range fixed 692928 128 := verified_hot (by decide +kernel)
private theorem interval693056 : Range fixed 693056 128 := verified_hot (by decide +kernel)
private theorem interval693184 : Range fixed 693184 128 := verified_hot (by decide +kernel)
private theorem interval693312 : Range fixed 693312 128 := verified_hot (by decide +kernel)
private theorem interval693440 : Range fixed 693440 128 := verified_hot (by decide +kernel)

theorem page674 : Range fixed 692544 1024 :=
  (((interval692544.append interval692672).append (interval692800.append interval692928)).append ((interval693056.append interval693184).append (interval693312.append interval693440)))

end Sic4.Anchor.Replay.GraphTrace
