import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 442689 through 443712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval442688 : Range fixed 442688 128 := verified_hot (by decide +kernel)
private theorem interval442816 : Range fixed 442816 128 := verified_hot (by decide +kernel)
private theorem interval442944 : Range fixed 442944 128 := verified_hot (by decide +kernel)
private theorem interval443072 : Range fixed 443072 128 := verified_hot (by decide +kernel)
private theorem interval443200 : Range fixed 443200 128 := verified_hot (by decide +kernel)
private theorem interval443328 : Range fixed 443328 128 := verified_hot (by decide +kernel)
private theorem interval443456 : Range fixed 443456 128 := verified_hot (by decide +kernel)
private theorem interval443584 : Range fixed 443584 128 := verified_hot (by decide +kernel)

theorem page430 : Range fixed 442688 1024 :=
  (((interval442688.append interval442816).append (interval442944.append interval443072)).append ((interval443200.append interval443328).append (interval443456.append interval443584)))

end Sic4.Anchor.Replay.GraphTrace
