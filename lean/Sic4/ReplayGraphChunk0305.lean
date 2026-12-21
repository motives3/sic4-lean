import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 314689 through 315712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval314688 : Range fixed 314688 128 := verified_hot (by decide +kernel)
private theorem interval314816 : Range fixed 314816 128 := verified_hot (by decide +kernel)
private theorem interval314944 : Range fixed 314944 128 := verified_hot (by decide +kernel)
private theorem interval315072 : Range fixed 315072 128 := verified_hot (by decide +kernel)
private theorem interval315200 : Range fixed 315200 128 := verified_hot (by decide +kernel)
private theorem interval315328 : Range fixed 315328 128 := verified_hot (by decide +kernel)
private theorem interval315456 : Range fixed 315456 128 := verified_hot (by decide +kernel)
private theorem interval315584 : Range fixed 315584 128 := verified_hot (by decide +kernel)

theorem page305 : Range fixed 314688 1024 :=
  (((interval314688.append interval314816).append (interval314944.append interval315072)).append ((interval315200.append interval315328).append (interval315456.append interval315584)))

end Sic4.Anchor.Replay.GraphTrace
