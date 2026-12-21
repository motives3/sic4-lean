import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 542017 through 543040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval542016 : Range fixed 542016 128 := verified_hot (by decide +kernel)
private theorem interval542144 : Range fixed 542144 128 := verified_hot (by decide +kernel)
private theorem interval542272 : Range fixed 542272 128 := verified_hot (by decide +kernel)
private theorem interval542400 : Range fixed 542400 128 := verified_hot (by decide +kernel)
private theorem interval542528 : Range fixed 542528 128 := verified_hot (by decide +kernel)
private theorem interval542656 : Range fixed 542656 128 := verified_hot (by decide +kernel)
private theorem interval542784 : Range fixed 542784 128 := verified_hot (by decide +kernel)
private theorem interval542912 : Range fixed 542912 128 := verified_hot (by decide +kernel)

theorem page527 : Range fixed 542016 1024 :=
  (((interval542016.append interval542144).append (interval542272.append interval542400)).append ((interval542528.append interval542656).append (interval542784.append interval542912)))

end Sic4.Anchor.Replay.GraphTrace
