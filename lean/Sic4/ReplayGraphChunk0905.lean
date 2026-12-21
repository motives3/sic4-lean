import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 929089 through 930112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval929088 : Range fixed 929088 128 := verified_hot (by decide +kernel)
private theorem interval929216 : Range fixed 929216 128 := verified_hot (by decide +kernel)
private theorem interval929344 : Range fixed 929344 128 := verified_hot (by decide +kernel)
private theorem interval929472 : Range fixed 929472 128 := verified_hot (by decide +kernel)
private theorem interval929600 : Range fixed 929600 128 := verified_hot (by decide +kernel)
private theorem interval929728 : Range fixed 929728 128 := verified_hot (by decide +kernel)
private theorem interval929856 : Range fixed 929856 128 := verified_hot (by decide +kernel)
private theorem interval929984 : Range fixed 929984 128 := verified_hot (by decide +kernel)

theorem page905 : Range fixed 929088 1024 :=
  (((interval929088.append interval929216).append (interval929344.append interval929472)).append ((interval929600.append interval929728).append (interval929856.append interval929984)))

end Sic4.Anchor.Replay.GraphTrace
