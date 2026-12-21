import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1073473 through 1074496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1073472 : Range fixed 1073472 128 := verified_hot (by decide +kernel)
private theorem interval1073600 : Range fixed 1073600 128 := verified_hot (by decide +kernel)
private theorem interval1073728 : Range fixed 1073728 128 := verified_hot (by decide +kernel)
private theorem interval1073856 : Range fixed 1073856 128 := verified_hot (by decide +kernel)
private theorem interval1073984 : Range fixed 1073984 128 := verified_hot (by decide +kernel)
private theorem interval1074112 : Range fixed 1074112 128 := verified_hot (by decide +kernel)
private theorem interval1074240 : Range fixed 1074240 128 := verified_hot (by decide +kernel)
private theorem interval1074368 : Range fixed 1074368 128 := verified_hot (by decide +kernel)

theorem page1046 : Range fixed 1073472 1024 :=
  (((interval1073472.append interval1073600).append (interval1073728.append interval1073856)).append ((interval1073984.append interval1074112).append (interval1074240.append interval1074368)))

end Sic4.Anchor.Replay.GraphTrace
