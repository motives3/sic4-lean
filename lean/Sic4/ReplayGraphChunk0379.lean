import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 390465 through 391488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval390464 : Range fixed 390464 128 := verified_hot (by decide +kernel)
private theorem interval390592 : Range fixed 390592 128 := verified_hot (by decide +kernel)
private theorem interval390720 : Range fixed 390720 128 := verified_hot (by decide +kernel)
private theorem interval390848 : Range fixed 390848 128 := verified_hot (by decide +kernel)
private theorem interval390976 : Range fixed 390976 128 := verified_hot (by decide +kernel)
private theorem interval391104 : Range fixed 391104 128 := verified_hot (by decide +kernel)
private theorem interval391232 : Range fixed 391232 128 := verified_hot (by decide +kernel)
private theorem interval391360 : Range fixed 391360 128 := verified_hot (by decide +kernel)

theorem page379 : Range fixed 390464 1024 :=
  (((interval390464.append interval390592).append (interval390720.append interval390848)).append ((interval390976.append interval391104).append (interval391232.append interval391360)))

end Sic4.Anchor.Replay.GraphTrace
