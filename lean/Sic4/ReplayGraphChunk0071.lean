import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 75073 through 76096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval75072 : Range fixed 75072 128 := verified_hot (by decide +kernel)
private theorem interval75200 : Range fixed 75200 128 := verified_hot (by decide +kernel)
private theorem interval75328 : Range fixed 75328 128 := verified_hot (by decide +kernel)
private theorem interval75456 : Range fixed 75456 128 := verified_hot (by decide +kernel)
private theorem interval75584 : Range fixed 75584 128 := verified_hot (by decide +kernel)
private theorem interval75712 : Range fixed 75712 128 := verified_hot (by decide +kernel)
private theorem interval75840 : Range fixed 75840 128 := verified_hot (by decide +kernel)
private theorem interval75968 : Range fixed 75968 128 := verified_hot (by decide +kernel)

theorem page71 : Range fixed 75072 1024 :=
  (((interval75072.append interval75200).append (interval75328.append interval75456)).append ((interval75584.append interval75712).append (interval75840.append interval75968)))

end Sic4.Anchor.Replay.GraphTrace
