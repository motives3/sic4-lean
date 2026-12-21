import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 653633 through 654656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval653632 : Range fixed 653632 128 := verified_hot (by decide +kernel)
private theorem interval653760 : Range fixed 653760 128 := verified_hot (by decide +kernel)
private theorem interval653888 : Range fixed 653888 128 := verified_hot (by decide +kernel)
private theorem interval654016 : Range fixed 654016 128 := verified_hot (by decide +kernel)
private theorem interval654144 : Range fixed 654144 128 := verified_hot (by decide +kernel)
private theorem interval654272 : Range fixed 654272 128 := verified_hot (by decide +kernel)
private theorem interval654400 : Range fixed 654400 128 := verified_hot (by decide +kernel)
private theorem interval654528 : Range fixed 654528 128 := verified_hot (by decide +kernel)

theorem page636 : Range fixed 653632 1024 :=
  (((interval653632.append interval653760).append (interval653888.append interval654016)).append ((interval654144.append interval654272).append (interval654400.append interval654528)))

end Sic4.Anchor.Replay.GraphTrace
