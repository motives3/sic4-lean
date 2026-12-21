import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 781633 through 782656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval781632 : Range fixed 781632 128 := verified_hot (by decide +kernel)
private theorem interval781760 : Range fixed 781760 128 := verified_hot (by decide +kernel)
private theorem interval781888 : Range fixed 781888 128 := verified_hot (by decide +kernel)
private theorem interval782016 : Range fixed 782016 128 := verified_hot (by decide +kernel)
private theorem interval782144 : Range fixed 782144 128 := verified_hot (by decide +kernel)
private theorem interval782272 : Range fixed 782272 128 := verified_hot (by decide +kernel)
private theorem interval782400 : Range fixed 782400 128 := verified_hot (by decide +kernel)
private theorem interval782528 : Range fixed 782528 128 := verified_hot (by decide +kernel)

theorem page761 : Range fixed 781632 1024 :=
  (((interval781632.append interval781760).append (interval781888.append interval782016)).append ((interval782144.append interval782272).append (interval782400.append interval782528)))

end Sic4.Anchor.Replay.GraphTrace
