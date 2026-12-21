import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 185665 through 186688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval185664 : Range fixed 185664 128 := verified_hot (by decide +kernel)
private theorem interval185792 : Range fixed 185792 128 := verified_hot (by decide +kernel)
private theorem interval185920 : Range fixed 185920 128 := verified_hot (by decide +kernel)
private theorem interval186048 : Range fixed 186048 128 := verified_hot (by decide +kernel)
private theorem interval186176 : Range fixed 186176 128 := verified_hot (by decide +kernel)
private theorem interval186304 : Range fixed 186304 128 := verified_hot (by decide +kernel)
private theorem interval186432 : Range fixed 186432 128 := verified_hot (by decide +kernel)
private theorem interval186560 : Range fixed 186560 128 := verified_hot (by decide +kernel)

theorem page179 : Range fixed 185664 1024 :=
  (((interval185664.append interval185792).append (interval185920.append interval186048)).append ((interval186176.append interval186304).append (interval186432.append interval186560)))

end Sic4.Anchor.Replay.GraphTrace
