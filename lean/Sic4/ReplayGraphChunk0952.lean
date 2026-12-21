import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 977217 through 978240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval977216 : Range fixed 977216 128 := verified_hot (by decide +kernel)
private theorem interval977344 : Range fixed 977344 128 := verified_hot (by decide +kernel)
private theorem interval977472 : Range fixed 977472 128 := verified_hot (by decide +kernel)
private theorem interval977600 : Range fixed 977600 128 := verified_hot (by decide +kernel)
private theorem interval977728 : Range fixed 977728 128 := verified_hot (by decide +kernel)
private theorem interval977856 : Range fixed 977856 128 := verified_hot (by decide +kernel)
private theorem interval977984 : Range fixed 977984 128 := verified_hot (by decide +kernel)
private theorem interval978112 : Range fixed 978112 128 := verified_hot (by decide +kernel)

theorem page952 : Range fixed 977216 1024 :=
  (((interval977216.append interval977344).append (interval977472.append interval977600)).append ((interval977728.append interval977856).append (interval977984.append interval978112)))

end Sic4.Anchor.Replay.GraphTrace
