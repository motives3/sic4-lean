import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 859457 through 860480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval859456 : Range fixed 859456 128 := verified_hot (by decide +kernel)
private theorem interval859584 : Range fixed 859584 128 := verified_hot (by decide +kernel)
private theorem interval859712 : Range fixed 859712 128 := verified_hot (by decide +kernel)
private theorem interval859840 : Range fixed 859840 128 := verified_hot (by decide +kernel)
private theorem interval859968 : Range fixed 859968 128 := verified_hot (by decide +kernel)
private theorem interval860096 : Range fixed 860096 128 := verified_hot (by decide +kernel)
private theorem interval860224 : Range fixed 860224 128 := verified_hot (by decide +kernel)
private theorem interval860352 : Range fixed 860352 128 := verified_hot (by decide +kernel)

theorem page837 : Range fixed 859456 1024 :=
  (((interval859456.append interval859584).append (interval859712.append interval859840)).append ((interval859968.append interval860096).append (interval860224.append interval860352)))

end Sic4.Anchor.Replay.GraphTrace
