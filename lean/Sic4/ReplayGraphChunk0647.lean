import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 664897 through 665920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval664896 : Range fixed 664896 128 := verified_hot (by decide +kernel)
private theorem interval665024 : Range fixed 665024 128 := verified_hot (by decide +kernel)
private theorem interval665152 : Range fixed 665152 128 := verified_hot (by decide +kernel)
private theorem interval665280 : Range fixed 665280 128 := verified_hot (by decide +kernel)
private theorem interval665408 : Range fixed 665408 128 := verified_hot (by decide +kernel)
private theorem interval665536 : Range fixed 665536 128 := verified_hot (by decide +kernel)
private theorem interval665664 : Range fixed 665664 128 := verified_hot (by decide +kernel)
private theorem interval665792 : Range fixed 665792 128 := verified_hot (by decide +kernel)

theorem page647 : Range fixed 664896 1024 :=
  (((interval664896.append interval665024).append (interval665152.append interval665280)).append ((interval665408.append interval665536).append (interval665664.append interval665792)))

end Sic4.Anchor.Replay.GraphTrace
