import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 807233 through 808256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval807232 : Range fixed 807232 128 := verified_hot (by decide +kernel)
private theorem interval807360 : Range fixed 807360 128 := verified_hot (by decide +kernel)
private theorem interval807488 : Range fixed 807488 128 := verified_hot (by decide +kernel)
private theorem interval807616 : Range fixed 807616 128 := verified_hot (by decide +kernel)
private theorem interval807744 : Range fixed 807744 128 := verified_hot (by decide +kernel)
private theorem interval807872 : Range fixed 807872 128 := verified_hot (by decide +kernel)
private theorem interval808000 : Range fixed 808000 128 := verified_hot (by decide +kernel)
private theorem interval808128 : Range fixed 808128 128 := verified_hot (by decide +kernel)

theorem page786 : Range fixed 807232 1024 :=
  (((interval807232.append interval807360).append (interval807488.append interval807616)).append ((interval807744.append interval807872).append (interval808000.append interval808128)))

end Sic4.Anchor.Replay.GraphTrace
