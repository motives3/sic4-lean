import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 697665 through 698688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval697664 : Range fixed 697664 128 := verified_hot (by decide +kernel)
private theorem interval697792 : Range fixed 697792 128 := verified_hot (by decide +kernel)
private theorem interval697920 : Range fixed 697920 128 := verified_hot (by decide +kernel)
private theorem interval698048 : Range fixed 698048 128 := verified_hot (by decide +kernel)
private theorem interval698176 : Range fixed 698176 128 := verified_hot (by decide +kernel)
private theorem interval698304 : Range fixed 698304 128 := verified_hot (by decide +kernel)
private theorem interval698432 : Range fixed 698432 128 := verified_hot (by decide +kernel)
private theorem interval698560 : Range fixed 698560 128 := verified_hot (by decide +kernel)

theorem page679 : Range fixed 697664 1024 :=
  (((interval697664.append interval697792).append (interval697920.append interval698048)).append ((interval698176.append interval698304).append (interval698432.append interval698560)))

end Sic4.Anchor.Replay.GraphTrace
