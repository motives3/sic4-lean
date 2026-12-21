import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 940353 through 941376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval940352 : Range fixed 940352 128 := verified_hot (by decide +kernel)
private theorem interval940480 : Range fixed 940480 128 := verified_hot (by decide +kernel)
private theorem interval940608 : Range fixed 940608 128 := verified_hot (by decide +kernel)
private theorem interval940736 : Range fixed 940736 128 := verified_hot (by decide +kernel)
private theorem interval940864 : Range fixed 940864 128 := verified_hot (by decide +kernel)
private theorem interval940992 : Range fixed 940992 128 := verified_hot (by decide +kernel)
private theorem interval941120 : Range fixed 941120 128 := verified_hot (by decide +kernel)
private theorem interval941248 : Range fixed 941248 128 := verified_hot (by decide +kernel)

theorem page916 : Range fixed 940352 1024 :=
  (((interval940352.append interval940480).append (interval940608.append interval940736)).append ((interval940864.append interval940992).append (interval941120.append interval941248)))

end Sic4.Anchor.Replay.GraphTrace
