import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 137537 through 138560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval137536 : Range fixed 137536 128 := verified_hot (by decide +kernel)
private theorem interval137664 : Range fixed 137664 128 := verified_hot (by decide +kernel)
private theorem interval137792 : Range fixed 137792 128 := verified_hot (by decide +kernel)
private theorem interval137920 : Range fixed 137920 128 := verified_hot (by decide +kernel)
private theorem interval138048 : Range fixed 138048 128 := verified_hot (by decide +kernel)
private theorem interval138176 : Range fixed 138176 128 := verified_hot (by decide +kernel)
private theorem interval138304 : Range fixed 138304 128 := verified_hot (by decide +kernel)
private theorem interval138432 : Range fixed 138432 128 := verified_hot (by decide +kernel)

theorem page132 : Range fixed 137536 1024 :=
  (((interval137536.append interval137664).append (interval137792.append interval137920)).append ((interval138048.append interval138176).append (interval138304.append interval138432)))

end Sic4.Anchor.Replay.GraphTrace
