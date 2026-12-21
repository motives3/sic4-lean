import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 13633 through 14656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval13632 : Range fixed 13632 128 := verified_hot (by decide +kernel)
private theorem interval13760 : Range fixed 13760 128 := verified_hot (by decide +kernel)
private theorem interval13888 : Range fixed 13888 128 := verified_hot (by decide +kernel)
private theorem interval14016 : Range fixed 14016 128 := verified_hot (by decide +kernel)
private theorem interval14144 : Range fixed 14144 128 := verified_hot (by decide +kernel)
private theorem interval14272 : Range fixed 14272 128 := verified_hot (by decide +kernel)
private theorem interval14400 : Range fixed 14400 128 := verified_hot (by decide +kernel)
private theorem interval14528 : Range fixed 14528 128 := verified_hot (by decide +kernel)

theorem page11 : Range fixed 13632 1024 :=
  (((interval13632.append interval13760).append (interval13888.append interval14016)).append ((interval14144.append interval14272).append (interval14400.append interval14528)))

end Sic4.Anchor.Replay.GraphTrace
