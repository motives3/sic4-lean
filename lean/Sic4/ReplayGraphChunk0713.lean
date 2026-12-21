import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 732481 through 733504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval732480 : Range fixed 732480 128 := verified_hot (by decide +kernel)
private theorem interval732608 : Range fixed 732608 128 := verified_hot (by decide +kernel)
private theorem interval732736 : Range fixed 732736 128 := verified_hot (by decide +kernel)
private theorem interval732864 : Range fixed 732864 128 := verified_hot (by decide +kernel)
private theorem interval732992 : Range fixed 732992 128 := verified_hot (by decide +kernel)
private theorem interval733120 : Range fixed 733120 128 := verified_hot (by decide +kernel)
private theorem interval733248 : Range fixed 733248 128 := verified_hot (by decide +kernel)
private theorem interval733376 : Range fixed 733376 128 := verified_hot (by decide +kernel)

theorem page713 : Range fixed 732480 1024 :=
  (((interval732480.append interval732608).append (interval732736.append interval732864)).append ((interval732992.append interval733120).append (interval733248.append interval733376)))

end Sic4.Anchor.Replay.GraphTrace
