import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 369985 through 371008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval369984 : Range fixed 369984 128 := verified_hot (by decide +kernel)
private theorem interval370112 : Range fixed 370112 128 := verified_hot (by decide +kernel)
private theorem interval370240 : Range fixed 370240 128 := verified_hot (by decide +kernel)
private theorem interval370368 : Range fixed 370368 128 := verified_hot (by decide +kernel)
private theorem interval370496 : Range fixed 370496 128 := verified_hot (by decide +kernel)
private theorem interval370624 : Range fixed 370624 128 := verified_hot (by decide +kernel)
private theorem interval370752 : Range fixed 370752 128 := verified_hot (by decide +kernel)
private theorem interval370880 : Range fixed 370880 128 := verified_hot (by decide +kernel)

theorem page359 : Range fixed 369984 1024 :=
  (((interval369984.append interval370112).append (interval370240.append interval370368)).append ((interval370496.append interval370624).append (interval370752.append interval370880)))

end Sic4.Anchor.Replay.GraphTrace
