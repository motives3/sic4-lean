import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 971073 through 972096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval971072 : Range fixed 971072 128 := verified_hot (by decide +kernel)
private theorem interval971200 : Range fixed 971200 128 := verified_hot (by decide +kernel)
private theorem interval971328 : Range fixed 971328 128 := verified_hot (by decide +kernel)
private theorem interval971456 : Range fixed 971456 128 := verified_hot (by decide +kernel)
private theorem interval971584 : Range fixed 971584 128 := verified_hot (by decide +kernel)
private theorem interval971712 : Range fixed 971712 128 := verified_hot (by decide +kernel)
private theorem interval971840 : Range fixed 971840 128 := verified_hot (by decide +kernel)
private theorem interval971968 : Range fixed 971968 128 := verified_hot (by decide +kernel)

theorem page946 : Range fixed 971072 1024 :=
  (((interval971072.append interval971200).append (interval971328.append interval971456)).append ((interval971584.append interval971712).append (interval971840.append interval971968)))

end Sic4.Anchor.Replay.GraphTrace
