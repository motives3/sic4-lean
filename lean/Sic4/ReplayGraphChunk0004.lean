import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 6465 through 7488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval6464 : Range fixed 6464 128 := verified_hot (by decide +kernel)
private theorem interval6592 : Range fixed 6592 128 := verified_hot (by decide +kernel)
private theorem interval6720 : Range fixed 6720 128 := verified_hot (by decide +kernel)
private theorem interval6848 : Range fixed 6848 128 := verified_hot (by decide +kernel)
private theorem interval6976 : Range fixed 6976 128 := verified_hot (by decide +kernel)
private theorem interval7104 : Range fixed 7104 128 := verified_hot (by decide +kernel)
private theorem interval7232 : Range fixed 7232 128 := verified_hot (by decide +kernel)
private theorem interval7360 : Range fixed 7360 128 := verified_hot (by decide +kernel)

theorem page4 : Range fixed 6464 1024 :=
  (((interval6464.append interval6592).append (interval6720.append interval6848)).append ((interval6976.append interval7104).append (interval7232.append interval7360)))

end Sic4.Anchor.Replay.GraphTrace
