import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 646465 through 647488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval646464 : Range fixed 646464 128 := verified_hot (by decide +kernel)
private theorem interval646592 : Range fixed 646592 128 := verified_hot (by decide +kernel)
private theorem interval646720 : Range fixed 646720 128 := verified_hot (by decide +kernel)
private theorem interval646848 : Range fixed 646848 128 := verified_hot (by decide +kernel)
private theorem interval646976 : Range fixed 646976 128 := verified_hot (by decide +kernel)
private theorem interval647104 : Range fixed 647104 128 := verified_hot (by decide +kernel)
private theorem interval647232 : Range fixed 647232 128 := verified_hot (by decide +kernel)
private theorem interval647360 : Range fixed 647360 128 := verified_hot (by decide +kernel)

theorem page629 : Range fixed 646464 1024 :=
  (((interval646464.append interval646592).append (interval646720.append interval646848)).append ((interval646976.append interval647104).append (interval647232.append interval647360)))

end Sic4.Anchor.Replay.GraphTrace
