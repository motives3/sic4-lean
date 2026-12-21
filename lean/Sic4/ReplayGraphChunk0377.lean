import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 388417 through 389440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval388416 : Range fixed 388416 128 := verified_hot (by decide +kernel)
private theorem interval388544 : Range fixed 388544 128 := verified_hot (by decide +kernel)
private theorem interval388672 : Range fixed 388672 128 := verified_hot (by decide +kernel)
private theorem interval388800 : Range fixed 388800 128 := verified_hot (by decide +kernel)
private theorem interval388928 : Range fixed 388928 128 := verified_hot (by decide +kernel)
private theorem interval389056 : Range fixed 389056 128 := verified_hot (by decide +kernel)
private theorem interval389184 : Range fixed 389184 128 := verified_hot (by decide +kernel)
private theorem interval389312 : Range fixed 389312 128 := verified_hot (by decide +kernel)

theorem page377 : Range fixed 388416 1024 :=
  (((interval388416.append interval388544).append (interval388672.append interval388800)).append ((interval388928.append interval389056).append (interval389184.append interval389312)))

end Sic4.Anchor.Replay.GraphTrace
