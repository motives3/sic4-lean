import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 91457 through 92480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval91456 : Range fixed 91456 128 := verified_hot (by decide +kernel)
private theorem interval91584 : Range fixed 91584 128 := verified_hot (by decide +kernel)
private theorem interval91712 : Range fixed 91712 128 := verified_hot (by decide +kernel)
private theorem interval91840 : Range fixed 91840 128 := verified_hot (by decide +kernel)
private theorem interval91968 : Range fixed 91968 128 := verified_hot (by decide +kernel)
private theorem interval92096 : Range fixed 92096 128 := verified_hot (by decide +kernel)
private theorem interval92224 : Range fixed 92224 128 := verified_hot (by decide +kernel)
private theorem interval92352 : Range fixed 92352 128 := verified_hot (by decide +kernel)

theorem page87 : Range fixed 91456 1024 :=
  (((interval91456.append interval91584).append (interval91712.append interval91840)).append ((interval91968.append interval92096).append (interval92224.append interval92352)))

end Sic4.Anchor.Replay.GraphTrace
