import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1067329 through 1068352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1067328 : Range fixed 1067328 128 := verified_hot (by decide +kernel)
private theorem interval1067456 : Range fixed 1067456 128 := verified_hot (by decide +kernel)
private theorem interval1067584 : Range fixed 1067584 128 := verified_hot (by decide +kernel)
private theorem interval1067712 : Range fixed 1067712 128 := verified_hot (by decide +kernel)
private theorem interval1067840 : Range fixed 1067840 128 := verified_hot (by decide +kernel)
private theorem interval1067968 : Range fixed 1067968 128 := verified_hot (by decide +kernel)
private theorem interval1068096 : Range fixed 1068096 128 := verified_hot (by decide +kernel)
private theorem interval1068224 : Range fixed 1068224 128 := verified_hot (by decide +kernel)

theorem page1040 : Range fixed 1067328 1024 :=
  (((interval1067328.append interval1067456).append (interval1067584.append interval1067712)).append ((interval1067840.append interval1067968).append (interval1068096.append interval1068224)))

end Sic4.Anchor.Replay.GraphTrace
