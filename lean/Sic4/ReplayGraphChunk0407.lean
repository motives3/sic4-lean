import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 419137 through 420160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval419136 : Range fixed 419136 128 := verified_hot (by decide +kernel)
private theorem interval419264 : Range fixed 419264 128 := verified_hot (by decide +kernel)
private theorem interval419392 : Range fixed 419392 128 := verified_hot (by decide +kernel)
private theorem interval419520 : Range fixed 419520 128 := verified_hot (by decide +kernel)
private theorem interval419648 : Range fixed 419648 128 := verified_hot (by decide +kernel)
private theorem interval419776 : Range fixed 419776 128 := verified_hot (by decide +kernel)
private theorem interval419904 : Range fixed 419904 128 := verified_hot (by decide +kernel)
private theorem interval420032 : Range fixed 420032 128 := verified_hot (by decide +kernel)

theorem page407 : Range fixed 419136 1024 :=
  (((interval419136.append interval419264).append (interval419392.append interval419520)).append ((interval419648.append interval419776).append (interval419904.append interval420032)))

end Sic4.Anchor.Replay.GraphTrace
