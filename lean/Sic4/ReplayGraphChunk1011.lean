import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1037633 through 1038656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1037632 : Range fixed 1037632 128 := verified_hot (by decide +kernel)
private theorem interval1037760 : Range fixed 1037760 128 := verified_hot (by decide +kernel)
private theorem interval1037888 : Range fixed 1037888 128 := verified_hot (by decide +kernel)
private theorem interval1038016 : Range fixed 1038016 128 := verified_hot (by decide +kernel)
private theorem interval1038144 : Range fixed 1038144 128 := verified_hot (by decide +kernel)
private theorem interval1038272 : Range fixed 1038272 128 := verified_hot (by decide +kernel)
private theorem interval1038400 : Range fixed 1038400 128 := verified_hot (by decide +kernel)
private theorem interval1038528 : Range fixed 1038528 128 := verified_hot (by decide +kernel)

theorem page1011 : Range fixed 1037632 1024 :=
  (((interval1037632.append interval1037760).append (interval1037888.append interval1038016)).append ((interval1038144.append interval1038272).append (interval1038400.append interval1038528)))

end Sic4.Anchor.Replay.GraphTrace
