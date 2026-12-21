import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 282945 through 283968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval282944 : Range fixed 282944 128 := verified_hot (by decide +kernel)
private theorem interval283072 : Range fixed 283072 128 := verified_hot (by decide +kernel)
private theorem interval283200 : Range fixed 283200 128 := verified_hot (by decide +kernel)
private theorem interval283328 : Range fixed 283328 128 := verified_hot (by decide +kernel)
private theorem interval283456 : Range fixed 283456 128 := verified_hot (by decide +kernel)
private theorem interval283584 : Range fixed 283584 128 := verified_hot (by decide +kernel)
private theorem interval283712 : Range fixed 283712 128 := verified_hot (by decide +kernel)
private theorem interval283840 : Range fixed 283840 128 := verified_hot (by decide +kernel)

theorem page274 : Range fixed 282944 1024 :=
  (((interval282944.append interval283072).append (interval283200.append interval283328)).append ((interval283456.append interval283584).append (interval283712.append interval283840)))

end Sic4.Anchor.Replay.GraphTrace
