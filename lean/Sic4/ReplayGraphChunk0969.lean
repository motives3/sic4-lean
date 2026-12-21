import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 994625 through 995648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval994624 : Range fixed 994624 128 := verified_hot (by decide +kernel)
private theorem interval994752 : Range fixed 994752 128 := verified_hot (by decide +kernel)
private theorem interval994880 : Range fixed 994880 128 := verified_hot (by decide +kernel)
private theorem interval995008 : Range fixed 995008 128 := verified_hot (by decide +kernel)
private theorem interval995136 : Range fixed 995136 128 := verified_hot (by decide +kernel)
private theorem interval995264 : Range fixed 995264 128 := verified_hot (by decide +kernel)
private theorem interval995392 : Range fixed 995392 128 := verified_hot (by decide +kernel)
private theorem interval995520 : Range fixed 995520 128 := verified_hot (by decide +kernel)

theorem page969 : Range fixed 994624 1024 :=
  (((interval994624.append interval994752).append (interval994880.append interval995008)).append ((interval995136.append interval995264).append (interval995392.append interval995520)))

end Sic4.Anchor.Replay.GraphTrace
