import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 410945 through 411968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval410944 : Range fixed 410944 128 := verified_hot (by decide +kernel)
private theorem interval411072 : Range fixed 411072 128 := verified_hot (by decide +kernel)
private theorem interval411200 : Range fixed 411200 128 := verified_hot (by decide +kernel)
private theorem interval411328 : Range fixed 411328 128 := verified_hot (by decide +kernel)
private theorem interval411456 : Range fixed 411456 128 := verified_hot (by decide +kernel)
private theorem interval411584 : Range fixed 411584 128 := verified_hot (by decide +kernel)
private theorem interval411712 : Range fixed 411712 128 := verified_hot (by decide +kernel)
private theorem interval411840 : Range fixed 411840 128 := verified_hot (by decide +kernel)

theorem page399 : Range fixed 410944 1024 :=
  (((interval410944.append interval411072).append (interval411200.append interval411328)).append ((interval411456.append interval411584).append (interval411712.append interval411840)))

end Sic4.Anchor.Replay.GraphTrace
