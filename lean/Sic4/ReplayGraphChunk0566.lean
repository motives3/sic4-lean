import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 581953 through 582976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval581952 : Range fixed 581952 128 := verified_hot (by decide +kernel)
private theorem interval582080 : Range fixed 582080 128 := verified_hot (by decide +kernel)
private theorem interval582208 : Range fixed 582208 128 := verified_hot (by decide +kernel)
private theorem interval582336 : Range fixed 582336 128 := verified_hot (by decide +kernel)
private theorem interval582464 : Range fixed 582464 128 := verified_hot (by decide +kernel)
private theorem interval582592 : Range fixed 582592 128 := verified_hot (by decide +kernel)
private theorem interval582720 : Range fixed 582720 128 := verified_hot (by decide +kernel)
private theorem interval582848 : Range fixed 582848 128 := verified_hot (by decide +kernel)

theorem page566 : Range fixed 581952 1024 :=
  (((interval581952.append interval582080).append (interval582208.append interval582336)).append ((interval582464.append interval582592).append (interval582720.append interval582848)))

end Sic4.Anchor.Replay.GraphTrace
