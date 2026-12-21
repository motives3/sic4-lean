import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 673089 through 674112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval673088 : Range fixed 673088 128 := verified_hot (by decide +kernel)
private theorem interval673216 : Range fixed 673216 128 := verified_hot (by decide +kernel)
private theorem interval673344 : Range fixed 673344 128 := verified_hot (by decide +kernel)
private theorem interval673472 : Range fixed 673472 128 := verified_hot (by decide +kernel)
private theorem interval673600 : Range fixed 673600 128 := verified_hot (by decide +kernel)
private theorem interval673728 : Range fixed 673728 128 := verified_hot (by decide +kernel)
private theorem interval673856 : Range fixed 673856 128 := verified_hot (by decide +kernel)
private theorem interval673984 : Range fixed 673984 128 := verified_hot (by decide +kernel)

theorem page655 : Range fixed 673088 1024 :=
  (((interval673088.append interval673216).append (interval673344.append interval673472)).append ((interval673600.append interval673728).append (interval673856.append interval673984)))

end Sic4.Anchor.Replay.GraphTrace
