import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 690497 through 691520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval690496 : Range fixed 690496 128 := verified_hot (by decide +kernel)
private theorem interval690624 : Range fixed 690624 128 := verified_hot (by decide +kernel)
private theorem interval690752 : Range fixed 690752 128 := verified_hot (by decide +kernel)
private theorem interval690880 : Range fixed 690880 128 := verified_hot (by decide +kernel)
private theorem interval691008 : Range fixed 691008 128 := verified_hot (by decide +kernel)
private theorem interval691136 : Range fixed 691136 128 := verified_hot (by decide +kernel)
private theorem interval691264 : Range fixed 691264 128 := verified_hot (by decide +kernel)
private theorem interval691392 : Range fixed 691392 128 := verified_hot (by decide +kernel)

theorem page672 : Range fixed 690496 1024 :=
  (((interval690496.append interval690624).append (interval690752.append interval690880)).append ((interval691008.append interval691136).append (interval691264.append interval691392)))

end Sic4.Anchor.Replay.GraphTrace
