import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 163137 through 164160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval163136 : Range fixed 163136 128 := verified_hot (by decide +kernel)
private theorem interval163264 : Range fixed 163264 128 := verified_hot (by decide +kernel)
private theorem interval163392 : Range fixed 163392 128 := verified_hot (by decide +kernel)
private theorem interval163520 : Range fixed 163520 128 := verified_hot (by decide +kernel)
private theorem interval163648 : Range fixed 163648 128 := verified_hot (by decide +kernel)
private theorem interval163776 : Range fixed 163776 128 := verified_hot (by decide +kernel)
private theorem interval163904 : Range fixed 163904 128 := verified_hot (by decide +kernel)
private theorem interval164032 : Range fixed 164032 128 := verified_hot (by decide +kernel)

theorem page157 : Range fixed 163136 1024 :=
  (((interval163136.append interval163264).append (interval163392.append interval163520)).append ((interval163648.append interval163776).append (interval163904.append interval164032)))

end Sic4.Anchor.Replay.GraphTrace
