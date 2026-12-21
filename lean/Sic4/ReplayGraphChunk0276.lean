import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 284993 through 286016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval284992 : Range fixed 284992 128 := verified_hot (by decide +kernel)
private theorem interval285120 : Range fixed 285120 128 := verified_hot (by decide +kernel)
private theorem interval285248 : Range fixed 285248 128 := verified_hot (by decide +kernel)
private theorem interval285376 : Range fixed 285376 128 := verified_hot (by decide +kernel)
private theorem interval285504 : Range fixed 285504 128 := verified_hot (by decide +kernel)
private theorem interval285632 : Range fixed 285632 128 := verified_hot (by decide +kernel)
private theorem interval285760 : Range fixed 285760 128 := verified_hot (by decide +kernel)
private theorem interval285888 : Range fixed 285888 128 := verified_hot (by decide +kernel)

theorem page276 : Range fixed 284992 1024 :=
  (((interval284992.append interval285120).append (interval285248.append interval285376)).append ((interval285504.append interval285632).append (interval285760.append interval285888)))

end Sic4.Anchor.Replay.GraphTrace
