import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 166209 through 167232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval166208 : Range fixed 166208 128 := verified_hot (by decide +kernel)
private theorem interval166336 : Range fixed 166336 128 := verified_hot (by decide +kernel)
private theorem interval166464 : Range fixed 166464 128 := verified_hot (by decide +kernel)
private theorem interval166592 : Range fixed 166592 128 := verified_hot (by decide +kernel)
private theorem interval166720 : Range fixed 166720 128 := verified_hot (by decide +kernel)
private theorem interval166848 : Range fixed 166848 128 := verified_hot (by decide +kernel)
private theorem interval166976 : Range fixed 166976 128 := verified_hot (by decide +kernel)
private theorem interval167104 : Range fixed 167104 128 := verified_hot (by decide +kernel)

theorem page160 : Range fixed 166208 1024 :=
  (((interval166208.append interval166336).append (interval166464.append interval166592)).append ((interval166720.append interval166848).append (interval166976.append interval167104)))

end Sic4.Anchor.Replay.GraphTrace
