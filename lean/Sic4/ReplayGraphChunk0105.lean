import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 109889 through 110912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval109888 : Range fixed 109888 128 := verified_hot (by decide +kernel)
private theorem interval110016 : Range fixed 110016 128 := verified_hot (by decide +kernel)
private theorem interval110144 : Range fixed 110144 128 := verified_hot (by decide +kernel)
private theorem interval110272 : Range fixed 110272 128 := verified_hot (by decide +kernel)
private theorem interval110400 : Range fixed 110400 128 := verified_hot (by decide +kernel)
private theorem interval110528 : Range fixed 110528 128 := verified_hot (by decide +kernel)
private theorem interval110656 : Range fixed 110656 128 := verified_hot (by decide +kernel)
private theorem interval110784 : Range fixed 110784 128 := verified_hot (by decide +kernel)

theorem page105 : Range fixed 109888 1024 :=
  (((interval109888.append interval110016).append (interval110144.append interval110272)).append ((interval110400.append interval110528).append (interval110656.append interval110784)))

end Sic4.Anchor.Replay.GraphTrace
