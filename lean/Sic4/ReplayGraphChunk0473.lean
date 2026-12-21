import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 486721 through 487744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval486720 : Range fixed 486720 128 := verified_hot (by decide +kernel)
private theorem interval486848 : Range fixed 486848 128 := verified_hot (by decide +kernel)
private theorem interval486976 : Range fixed 486976 128 := verified_hot (by decide +kernel)
private theorem interval487104 : Range fixed 487104 128 := verified_hot (by decide +kernel)
private theorem interval487232 : Range fixed 487232 128 := verified_hot (by decide +kernel)
private theorem interval487360 : Range fixed 487360 128 := verified_hot (by decide +kernel)
private theorem interval487488 : Range fixed 487488 128 := verified_hot (by decide +kernel)
private theorem interval487616 : Range fixed 487616 128 := verified_hot (by decide +kernel)

theorem page473 : Range fixed 486720 1024 :=
  (((interval486720.append interval486848).append (interval486976.append interval487104)).append ((interval487232.append interval487360).append (interval487488.append interval487616)))

end Sic4.Anchor.Replay.GraphTrace
