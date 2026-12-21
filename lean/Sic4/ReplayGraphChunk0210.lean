import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 217409 through 218432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval217408 : Range fixed 217408 128 := verified_hot (by decide +kernel)
private theorem interval217536 : Range fixed 217536 128 := verified_hot (by decide +kernel)
private theorem interval217664 : Range fixed 217664 128 := verified_hot (by decide +kernel)
private theorem interval217792 : Range fixed 217792 128 := verified_hot (by decide +kernel)
private theorem interval217920 : Range fixed 217920 128 := verified_hot (by decide +kernel)
private theorem interval218048 : Range fixed 218048 128 := verified_hot (by decide +kernel)
private theorem interval218176 : Range fixed 218176 128 := verified_hot (by decide +kernel)
private theorem interval218304 : Range fixed 218304 128 := verified_hot (by decide +kernel)

theorem page210 : Range fixed 217408 1024 :=
  (((interval217408.append interval217536).append (interval217664.append interval217792)).append ((interval217920.append interval218048).append (interval218176.append interval218304)))

end Sic4.Anchor.Replay.GraphTrace
