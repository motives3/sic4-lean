import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 606529 through 607552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval606528 : Range fixed 606528 128 := verified_hot (by decide +kernel)
private theorem interval606656 : Range fixed 606656 128 := verified_hot (by decide +kernel)
private theorem interval606784 : Range fixed 606784 128 := verified_hot (by decide +kernel)
private theorem interval606912 : Range fixed 606912 128 := verified_hot (by decide +kernel)
private theorem interval607040 : Range fixed 607040 128 := verified_hot (by decide +kernel)
private theorem interval607168 : Range fixed 607168 128 := verified_hot (by decide +kernel)
private theorem interval607296 : Range fixed 607296 128 := verified_hot (by decide +kernel)
private theorem interval607424 : Range fixed 607424 128 := verified_hot (by decide +kernel)

theorem page590 : Range fixed 606528 1024 :=
  (((interval606528.append interval606656).append (interval606784.append interval606912)).append ((interval607040.append interval607168).append (interval607296.append interval607424)))

end Sic4.Anchor.Replay.GraphTrace
