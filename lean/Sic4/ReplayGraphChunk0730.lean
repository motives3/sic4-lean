import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 749889 through 750912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval749888 : Range fixed 749888 128 := verified_hot (by decide +kernel)
private theorem interval750016 : Range fixed 750016 128 := verified_hot (by decide +kernel)
private theorem interval750144 : Range fixed 750144 128 := verified_hot (by decide +kernel)
private theorem interval750272 : Range fixed 750272 128 := verified_hot (by decide +kernel)
private theorem interval750400 : Range fixed 750400 128 := verified_hot (by decide +kernel)
private theorem interval750528 : Range fixed 750528 128 := verified_hot (by decide +kernel)
private theorem interval750656 : Range fixed 750656 128 := verified_hot (by decide +kernel)
private theorem interval750784 : Range fixed 750784 128 := verified_hot (by decide +kernel)

theorem page730 : Range fixed 749888 1024 :=
  (((interval749888.append interval750016).append (interval750144.append interval750272)).append ((interval750400.append interval750528).append (interval750656.append interval750784)))

end Sic4.Anchor.Replay.GraphTrace
