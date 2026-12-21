import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 146753 through 147776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval146752 : Range fixed 146752 128 := verified_hot (by decide +kernel)
private theorem interval146880 : Range fixed 146880 128 := verified_hot (by decide +kernel)
private theorem interval147008 : Range fixed 147008 128 := verified_hot (by decide +kernel)
private theorem interval147136 : Range fixed 147136 128 := verified_hot (by decide +kernel)
private theorem interval147264 : Range fixed 147264 128 := verified_hot (by decide +kernel)
private theorem interval147392 : Range fixed 147392 128 := verified_hot (by decide +kernel)
private theorem interval147520 : Range fixed 147520 128 := verified_hot (by decide +kernel)
private theorem interval147648 : Range fixed 147648 128 := verified_hot (by decide +kernel)

theorem page141 : Range fixed 146752 1024 :=
  (((interval146752.append interval146880).append (interval147008.append interval147136)).append ((interval147264.append interval147392).append (interval147520.append interval147648)))

end Sic4.Anchor.Replay.GraphTrace
