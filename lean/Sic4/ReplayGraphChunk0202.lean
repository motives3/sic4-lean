import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 209217 through 210240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval209216 : Range fixed 209216 128 := verified_hot (by decide +kernel)
private theorem interval209344 : Range fixed 209344 128 := verified_hot (by decide +kernel)
private theorem interval209472 : Range fixed 209472 128 := verified_hot (by decide +kernel)
private theorem interval209600 : Range fixed 209600 128 := verified_hot (by decide +kernel)
private theorem interval209728 : Range fixed 209728 128 := verified_hot (by decide +kernel)
private theorem interval209856 : Range fixed 209856 128 := verified_hot (by decide +kernel)
private theorem interval209984 : Range fixed 209984 128 := verified_hot (by decide +kernel)
private theorem interval210112 : Range fixed 210112 128 := verified_hot (by decide +kernel)

theorem page202 : Range fixed 209216 1024 :=
  (((interval209216.append interval209344).append (interval209472.append interval209600)).append ((interval209728.append interval209856).append (interval209984.append interval210112)))

end Sic4.Anchor.Replay.GraphTrace
