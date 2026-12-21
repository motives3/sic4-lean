import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 364865 through 365888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval364864 : Range fixed 364864 128 := verified_hot (by decide +kernel)
private theorem interval364992 : Range fixed 364992 128 := verified_hot (by decide +kernel)
private theorem interval365120 : Range fixed 365120 128 := verified_hot (by decide +kernel)
private theorem interval365248 : Range fixed 365248 128 := verified_hot (by decide +kernel)
private theorem interval365376 : Range fixed 365376 128 := verified_hot (by decide +kernel)
private theorem interval365504 : Range fixed 365504 128 := verified_hot (by decide +kernel)
private theorem interval365632 : Range fixed 365632 128 := verified_hot (by decide +kernel)
private theorem interval365760 : Range fixed 365760 128 := verified_hot (by decide +kernel)

theorem page354 : Range fixed 364864 1024 :=
  (((interval364864.append interval364992).append (interval365120.append interval365248)).append ((interval365376.append interval365504).append (interval365632.append interval365760)))

end Sic4.Anchor.Replay.GraphTrace
