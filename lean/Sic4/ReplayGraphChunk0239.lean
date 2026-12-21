import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 247105 through 248128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval247104 : Range fixed 247104 128 := verified_hot (by decide +kernel)
private theorem interval247232 : Range fixed 247232 128 := verified_hot (by decide +kernel)
private theorem interval247360 : Range fixed 247360 128 := verified_hot (by decide +kernel)
private theorem interval247488 : Range fixed 247488 128 := verified_hot (by decide +kernel)
private theorem interval247616 : Range fixed 247616 128 := verified_hot (by decide +kernel)
private theorem interval247744 : Range fixed 247744 128 := verified_hot (by decide +kernel)
private theorem interval247872 : Range fixed 247872 128 := verified_hot (by decide +kernel)
private theorem interval248000 : Range fixed 248000 128 := verified_hot (by decide +kernel)

theorem page239 : Range fixed 247104 1024 :=
  (((interval247104.append interval247232).append (interval247360.append interval247488)).append ((interval247616.append interval247744).append (interval247872.append interval248000)))

end Sic4.Anchor.Replay.GraphTrace
