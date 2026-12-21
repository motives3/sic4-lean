import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 174401 through 175424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval174400 : Range fixed 174400 128 := verified_hot (by decide +kernel)
private theorem interval174528 : Range fixed 174528 128 := verified_hot (by decide +kernel)
private theorem interval174656 : Range fixed 174656 128 := verified_hot (by decide +kernel)
private theorem interval174784 : Range fixed 174784 128 := verified_hot (by decide +kernel)
private theorem interval174912 : Range fixed 174912 128 := verified_hot (by decide +kernel)
private theorem interval175040 : Range fixed 175040 128 := verified_hot (by decide +kernel)
private theorem interval175168 : Range fixed 175168 128 := verified_hot (by decide +kernel)
private theorem interval175296 : Range fixed 175296 128 := verified_hot (by decide +kernel)

theorem page168 : Range fixed 174400 1024 :=
  (((interval174400.append interval174528).append (interval174656.append interval174784)).append ((interval174912.append interval175040).append (interval175168.append interval175296)))

end Sic4.Anchor.Replay.GraphTrace
