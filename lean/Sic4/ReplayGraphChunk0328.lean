import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 338241 through 339264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval338240 : Range fixed 338240 128 := verified_hot (by decide +kernel)
private theorem interval338368 : Range fixed 338368 128 := verified_hot (by decide +kernel)
private theorem interval338496 : Range fixed 338496 128 := verified_hot (by decide +kernel)
private theorem interval338624 : Range fixed 338624 128 := verified_hot (by decide +kernel)
private theorem interval338752 : Range fixed 338752 128 := verified_hot (by decide +kernel)
private theorem interval338880 : Range fixed 338880 128 := verified_hot (by decide +kernel)
private theorem interval339008 : Range fixed 339008 128 := verified_hot (by decide +kernel)
private theorem interval339136 : Range fixed 339136 128 := verified_hot (by decide +kernel)

theorem page328 : Range fixed 338240 1024 :=
  (((interval338240.append interval338368).append (interval338496.append interval338624)).append ((interval338752.append interval338880).append (interval339008.append interval339136)))

end Sic4.Anchor.Replay.GraphTrace
