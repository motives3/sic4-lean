import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 524609 through 525632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval524608 : Range fixed 524608 128 := verified_hot (by decide +kernel)
private theorem interval524736 : Range fixed 524736 128 := verified_hot (by decide +kernel)
private theorem interval524864 : Range fixed 524864 128 := verified_hot (by decide +kernel)
private theorem interval524992 : Range fixed 524992 128 := verified_hot (by decide +kernel)
private theorem interval525120 : Range fixed 525120 128 := verified_hot (by decide +kernel)
private theorem interval525248 : Range fixed 525248 128 := verified_hot (by decide +kernel)
private theorem interval525376 : Range fixed 525376 128 := verified_hot (by decide +kernel)
private theorem interval525504 : Range fixed 525504 128 := verified_hot (by decide +kernel)

theorem page510 : Range fixed 524608 1024 :=
  (((interval524608.append interval524736).append (interval524864.append interval524992)).append ((interval525120.append interval525248).append (interval525376.append interval525504)))

end Sic4.Anchor.Replay.GraphTrace
