import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 86337 through 87360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval86336 : Range fixed 86336 128 := verified_hot (by decide +kernel)
private theorem interval86464 : Range fixed 86464 128 := verified_hot (by decide +kernel)
private theorem interval86592 : Range fixed 86592 128 := verified_hot (by decide +kernel)
private theorem interval86720 : Range fixed 86720 128 := verified_hot (by decide +kernel)
private theorem interval86848 : Range fixed 86848 128 := verified_hot (by decide +kernel)
private theorem interval86976 : Range fixed 86976 128 := verified_hot (by decide +kernel)
private theorem interval87104 : Range fixed 87104 128 := verified_hot (by decide +kernel)
private theorem interval87232 : Range fixed 87232 128 := verified_hot (by decide +kernel)

theorem page82 : Range fixed 86336 1024 :=
  (((interval86336.append interval86464).append (interval86592.append interval86720)).append ((interval86848.append interval86976).append (interval87104.append interval87232)))

end Sic4.Anchor.Replay.GraphTrace
