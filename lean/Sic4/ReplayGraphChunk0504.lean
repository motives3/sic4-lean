import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 518465 through 519488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval518464 : Range fixed 518464 128 := verified_hot (by decide +kernel)
private theorem interval518592 : Range fixed 518592 128 := verified_hot (by decide +kernel)
private theorem interval518720 : Range fixed 518720 128 := verified_hot (by decide +kernel)
private theorem interval518848 : Range fixed 518848 128 := verified_hot (by decide +kernel)
private theorem interval518976 : Range fixed 518976 128 := verified_hot (by decide +kernel)
private theorem interval519104 : Range fixed 519104 128 := verified_hot (by decide +kernel)
private theorem interval519232 : Range fixed 519232 128 := verified_hot (by decide +kernel)
private theorem interval519360 : Range fixed 519360 128 := verified_hot (by decide +kernel)

theorem page504 : Range fixed 518464 1024 :=
  (((interval518464.append interval518592).append (interval518720.append interval518848)).append ((interval518976.append interval519104).append (interval519232.append interval519360)))

end Sic4.Anchor.Replay.GraphTrace
