import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 899393 through 900416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval899392 : Range fixed 899392 128 := verified_hot (by decide +kernel)
private theorem interval899520 : Range fixed 899520 128 := verified_hot (by decide +kernel)
private theorem interval899648 : Range fixed 899648 128 := verified_hot (by decide +kernel)
private theorem interval899776 : Range fixed 899776 128 := verified_hot (by decide +kernel)
private theorem interval899904 : Range fixed 899904 128 := verified_hot (by decide +kernel)
private theorem interval900032 : Range fixed 900032 128 := verified_hot (by decide +kernel)
private theorem interval900160 : Range fixed 900160 128 := verified_hot (by decide +kernel)
private theorem interval900288 : Range fixed 900288 128 := verified_hot (by decide +kernel)

theorem page876 : Range fixed 899392 1024 :=
  (((interval899392.append interval899520).append (interval899648.append interval899776)).append ((interval899904.append interval900032).append (interval900160.append interval900288)))

end Sic4.Anchor.Replay.GraphTrace
