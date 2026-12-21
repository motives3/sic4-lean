import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 637249 through 638272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval637248 : Range fixed 637248 128 := verified_hot (by decide +kernel)
private theorem interval637376 : Range fixed 637376 128 := verified_hot (by decide +kernel)
private theorem interval637504 : Range fixed 637504 128 := verified_hot (by decide +kernel)
private theorem interval637632 : Range fixed 637632 128 := verified_hot (by decide +kernel)
private theorem interval637760 : Range fixed 637760 128 := verified_hot (by decide +kernel)
private theorem interval637888 : Range fixed 637888 128 := verified_hot (by decide +kernel)
private theorem interval638016 : Range fixed 638016 128 := verified_hot (by decide +kernel)
private theorem interval638144 : Range fixed 638144 128 := verified_hot (by decide +kernel)

theorem page620 : Range fixed 637248 1024 :=
  (((interval637248.append interval637376).append (interval637504.append interval637632)).append ((interval637760.append interval637888).append (interval638016.append interval638144)))

end Sic4.Anchor.Replay.GraphTrace
