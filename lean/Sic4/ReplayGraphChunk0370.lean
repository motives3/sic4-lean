import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 381249 through 382272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval381248 : Range fixed 381248 128 := verified_hot (by decide +kernel)
private theorem interval381376 : Range fixed 381376 128 := verified_hot (by decide +kernel)
private theorem interval381504 : Range fixed 381504 128 := verified_hot (by decide +kernel)
private theorem interval381632 : Range fixed 381632 128 := verified_hot (by decide +kernel)
private theorem interval381760 : Range fixed 381760 128 := verified_hot (by decide +kernel)
private theorem interval381888 : Range fixed 381888 128 := verified_hot (by decide +kernel)
private theorem interval382016 : Range fixed 382016 128 := verified_hot (by decide +kernel)
private theorem interval382144 : Range fixed 382144 128 := verified_hot (by decide +kernel)

theorem page370 : Range fixed 381248 1024 :=
  (((interval381248.append interval381376).append (interval381504.append interval381632)).append ((interval381760.append interval381888).append (interval382016.append interval382144)))

end Sic4.Anchor.Replay.GraphTrace
