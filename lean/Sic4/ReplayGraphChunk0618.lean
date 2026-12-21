import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 635201 through 636224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval635200 : Range fixed 635200 128 := verified_hot (by decide +kernel)
private theorem interval635328 : Range fixed 635328 128 := verified_hot (by decide +kernel)
private theorem interval635456 : Range fixed 635456 128 := verified_hot (by decide +kernel)
private theorem interval635584 : Range fixed 635584 128 := verified_hot (by decide +kernel)
private theorem interval635712 : Range fixed 635712 128 := verified_hot (by decide +kernel)
private theorem interval635840 : Range fixed 635840 128 := verified_hot (by decide +kernel)
private theorem interval635968 : Range fixed 635968 128 := verified_hot (by decide +kernel)
private theorem interval636096 : Range fixed 636096 128 := verified_hot (by decide +kernel)

theorem page618 : Range fixed 635200 1024 :=
  (((interval635200.append interval635328).append (interval635456.append interval635584)).append ((interval635712.append interval635840).append (interval635968.append interval636096)))

end Sic4.Anchor.Replay.GraphTrace
