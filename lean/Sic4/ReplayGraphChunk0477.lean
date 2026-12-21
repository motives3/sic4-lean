import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 490817 through 491840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval490816 : Range fixed 490816 128 := verified_hot (by decide +kernel)
private theorem interval490944 : Range fixed 490944 128 := verified_hot (by decide +kernel)
private theorem interval491072 : Range fixed 491072 128 := verified_hot (by decide +kernel)
private theorem interval491200 : Range fixed 491200 128 := verified_hot (by decide +kernel)
private theorem interval491328 : Range fixed 491328 128 := verified_hot (by decide +kernel)
private theorem interval491456 : Range fixed 491456 128 := verified_hot (by decide +kernel)
private theorem interval491584 : Range fixed 491584 128 := verified_hot (by decide +kernel)
private theorem interval491712 : Range fixed 491712 128 := verified_hot (by decide +kernel)

theorem page477 : Range fixed 490816 1024 :=
  (((interval490816.append interval490944).append (interval491072.append interval491200)).append ((interval491328.append interval491456).append (interval491584.append interval491712)))

end Sic4.Anchor.Replay.GraphTrace
