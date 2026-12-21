import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 330049 through 331072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval330048 : Range fixed 330048 128 := verified_hot (by decide +kernel)
private theorem interval330176 : Range fixed 330176 128 := verified_hot (by decide +kernel)
private theorem interval330304 : Range fixed 330304 128 := verified_hot (by decide +kernel)
private theorem interval330432 : Range fixed 330432 128 := verified_hot (by decide +kernel)
private theorem interval330560 : Range fixed 330560 128 := verified_hot (by decide +kernel)
private theorem interval330688 : Range fixed 330688 128 := verified_hot (by decide +kernel)
private theorem interval330816 : Range fixed 330816 128 := verified_hot (by decide +kernel)
private theorem interval330944 : Range fixed 330944 128 := verified_hot (by decide +kernel)

theorem page320 : Range fixed 330048 1024 :=
  (((interval330048.append interval330176).append (interval330304.append interval330432)).append ((interval330560.append interval330688).append (interval330816.append interval330944)))

end Sic4.Anchor.Replay.GraphTrace
