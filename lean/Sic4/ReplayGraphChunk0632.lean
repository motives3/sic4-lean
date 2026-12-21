import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 649537 through 650560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval649536 : Range fixed 649536 128 := verified_hot (by decide +kernel)
private theorem interval649664 : Range fixed 649664 128 := verified_hot (by decide +kernel)
private theorem interval649792 : Range fixed 649792 128 := verified_hot (by decide +kernel)
private theorem interval649920 : Range fixed 649920 128 := verified_hot (by decide +kernel)
private theorem interval650048 : Range fixed 650048 128 := verified_hot (by decide +kernel)
private theorem interval650176 : Range fixed 650176 128 := verified_hot (by decide +kernel)
private theorem interval650304 : Range fixed 650304 128 := verified_hot (by decide +kernel)
private theorem interval650432 : Range fixed 650432 128 := verified_hot (by decide +kernel)

theorem page632 : Range fixed 649536 1024 :=
  (((interval649536.append interval649664).append (interval649792.append interval649920)).append ((interval650048.append interval650176).append (interval650304.append interval650432)))

end Sic4.Anchor.Replay.GraphTrace
