import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 739649 through 740672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval739648 : Range fixed 739648 128 := verified_hot (by decide +kernel)
private theorem interval739776 : Range fixed 739776 128 := verified_hot (by decide +kernel)
private theorem interval739904 : Range fixed 739904 128 := verified_hot (by decide +kernel)
private theorem interval740032 : Range fixed 740032 128 := verified_hot (by decide +kernel)
private theorem interval740160 : Range fixed 740160 128 := verified_hot (by decide +kernel)
private theorem interval740288 : Range fixed 740288 128 := verified_hot (by decide +kernel)
private theorem interval740416 : Range fixed 740416 128 := verified_hot (by decide +kernel)
private theorem interval740544 : Range fixed 740544 128 := verified_hot (by decide +kernel)

theorem page720 : Range fixed 739648 1024 :=
  (((interval739648.append interval739776).append (interval739904.append interval740032)).append ((interval740160.append interval740288).append (interval740416.append interval740544)))

end Sic4.Anchor.Replay.GraphTrace
