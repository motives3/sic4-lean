import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 721217 through 722240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval721216 : Range fixed 721216 128 := verified_hot (by decide +kernel)
private theorem interval721344 : Range fixed 721344 128 := verified_hot (by decide +kernel)
private theorem interval721472 : Range fixed 721472 128 := verified_hot (by decide +kernel)
private theorem interval721600 : Range fixed 721600 128 := verified_hot (by decide +kernel)
private theorem interval721728 : Range fixed 721728 128 := verified_hot (by decide +kernel)
private theorem interval721856 : Range fixed 721856 128 := verified_hot (by decide +kernel)
private theorem interval721984 : Range fixed 721984 128 := verified_hot (by decide +kernel)
private theorem interval722112 : Range fixed 722112 128 := verified_hot (by decide +kernel)

theorem page702 : Range fixed 721216 1024 :=
  (((interval721216.append interval721344).append (interval721472.append interval721600)).append ((interval721728.append interval721856).append (interval721984.append interval722112)))

end Sic4.Anchor.Replay.GraphTrace
