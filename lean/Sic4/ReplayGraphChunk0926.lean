import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 950593 through 951616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval950592 : Range fixed 950592 128 := verified_hot (by decide +kernel)
private theorem interval950720 : Range fixed 950720 128 := verified_hot (by decide +kernel)
private theorem interval950848 : Range fixed 950848 128 := verified_hot (by decide +kernel)
private theorem interval950976 : Range fixed 950976 128 := verified_hot (by decide +kernel)
private theorem interval951104 : Range fixed 951104 128 := verified_hot (by decide +kernel)
private theorem interval951232 : Range fixed 951232 128 := verified_hot (by decide +kernel)
private theorem interval951360 : Range fixed 951360 128 := verified_hot (by decide +kernel)
private theorem interval951488 : Range fixed 951488 128 := verified_hot (by decide +kernel)

theorem page926 : Range fixed 950592 1024 :=
  (((interval950592.append interval950720).append (interval950848.append interval950976)).append ((interval951104.append interval951232).append (interval951360.append interval951488)))

end Sic4.Anchor.Replay.GraphTrace
