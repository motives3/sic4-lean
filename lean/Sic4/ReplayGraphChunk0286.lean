import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 295233 through 296256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval295232 : Range fixed 295232 128 := verified_hot (by decide +kernel)
private theorem interval295360 : Range fixed 295360 128 := verified_hot (by decide +kernel)
private theorem interval295488 : Range fixed 295488 128 := verified_hot (by decide +kernel)
private theorem interval295616 : Range fixed 295616 128 := verified_hot (by decide +kernel)
private theorem interval295744 : Range fixed 295744 128 := verified_hot (by decide +kernel)
private theorem interval295872 : Range fixed 295872 128 := verified_hot (by decide +kernel)
private theorem interval296000 : Range fixed 296000 128 := verified_hot (by decide +kernel)
private theorem interval296128 : Range fixed 296128 128 := verified_hot (by decide +kernel)

theorem page286 : Range fixed 295232 1024 :=
  (((interval295232.append interval295360).append (interval295488.append interval295616)).append ((interval295744.append interval295872).append (interval296000.append interval296128)))

end Sic4.Anchor.Replay.GraphTrace
