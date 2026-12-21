import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 236865 through 237888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval236864 : Range fixed 236864 128 := verified_hot (by decide +kernel)
private theorem interval236992 : Range fixed 236992 128 := verified_hot (by decide +kernel)
private theorem interval237120 : Range fixed 237120 128 := verified_hot (by decide +kernel)
private theorem interval237248 : Range fixed 237248 128 := verified_hot (by decide +kernel)
private theorem interval237376 : Range fixed 237376 128 := verified_hot (by decide +kernel)
private theorem interval237504 : Range fixed 237504 128 := verified_hot (by decide +kernel)
private theorem interval237632 : Range fixed 237632 128 := verified_hot (by decide +kernel)
private theorem interval237760 : Range fixed 237760 128 := verified_hot (by decide +kernel)

theorem page229 : Range fixed 236864 1024 :=
  (((interval236864.append interval236992).append (interval237120.append interval237248)).append ((interval237376.append interval237504).append (interval237632.append interval237760)))

end Sic4.Anchor.Replay.GraphTrace
