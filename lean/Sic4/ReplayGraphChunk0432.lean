import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 444737 through 445760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval444736 : Range fixed 444736 128 := verified_hot (by decide +kernel)
private theorem interval444864 : Range fixed 444864 128 := verified_hot (by decide +kernel)
private theorem interval444992 : Range fixed 444992 128 := verified_hot (by decide +kernel)
private theorem interval445120 : Range fixed 445120 128 := verified_hot (by decide +kernel)
private theorem interval445248 : Range fixed 445248 128 := verified_hot (by decide +kernel)
private theorem interval445376 : Range fixed 445376 128 := verified_hot (by decide +kernel)
private theorem interval445504 : Range fixed 445504 128 := verified_hot (by decide +kernel)
private theorem interval445632 : Range fixed 445632 128 := verified_hot (by decide +kernel)

theorem page432 : Range fixed 444736 1024 :=
  (((interval444736.append interval444864).append (interval444992.append interval445120)).append ((interval445248.append interval445376).append (interval445504.append interval445632)))

end Sic4.Anchor.Replay.GraphTrace
