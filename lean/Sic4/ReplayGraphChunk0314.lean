import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 323905 through 324928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval323904 : Range fixed 323904 128 := verified_hot (by decide +kernel)
private theorem interval324032 : Range fixed 324032 128 := verified_hot (by decide +kernel)
private theorem interval324160 : Range fixed 324160 128 := verified_hot (by decide +kernel)
private theorem interval324288 : Range fixed 324288 128 := verified_hot (by decide +kernel)
private theorem interval324416 : Range fixed 324416 128 := verified_hot (by decide +kernel)
private theorem interval324544 : Range fixed 324544 128 := verified_hot (by decide +kernel)
private theorem interval324672 : Range fixed 324672 128 := verified_hot (by decide +kernel)
private theorem interval324800 : Range fixed 324800 128 := verified_hot (by decide +kernel)

theorem page314 : Range fixed 323904 1024 :=
  (((interval323904.append interval324032).append (interval324160.append interval324288)).append ((interval324416.append interval324544).append (interval324672.append interval324800)))

end Sic4.Anchor.Replay.GraphTrace
