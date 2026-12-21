import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 536897 through 537920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval536896 : Range fixed 536896 128 := verified_hot (by decide +kernel)
private theorem interval537024 : Range fixed 537024 128 := verified_hot (by decide +kernel)
private theorem interval537152 : Range fixed 537152 128 := verified_hot (by decide +kernel)
private theorem interval537280 : Range fixed 537280 128 := verified_hot (by decide +kernel)
private theorem interval537408 : Range fixed 537408 128 := verified_hot (by decide +kernel)
private theorem interval537536 : Range fixed 537536 128 := verified_hot (by decide +kernel)
private theorem interval537664 : Range fixed 537664 128 := verified_hot (by decide +kernel)
private theorem interval537792 : Range fixed 537792 128 := verified_hot (by decide +kernel)

theorem page522 : Range fixed 536896 1024 :=
  (((interval536896.append interval537024).append (interval537152.append interval537280)).append ((interval537408.append interval537536).append (interval537664.append interval537792)))

end Sic4.Anchor.Replay.GraphTrace
