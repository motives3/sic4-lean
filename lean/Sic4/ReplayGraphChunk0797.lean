import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 818497 through 819520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval818496 : Range fixed 818496 128 := verified_hot (by decide +kernel)
private theorem interval818624 : Range fixed 818624 128 := verified_hot (by decide +kernel)
private theorem interval818752 : Range fixed 818752 128 := verified_hot (by decide +kernel)
private theorem interval818880 : Range fixed 818880 128 := verified_hot (by decide +kernel)
private theorem interval819008 : Range fixed 819008 128 := verified_hot (by decide +kernel)
private theorem interval819136 : Range fixed 819136 128 := verified_hot (by decide +kernel)
private theorem interval819264 : Range fixed 819264 128 := verified_hot (by decide +kernel)
private theorem interval819392 : Range fixed 819392 128 := verified_hot (by decide +kernel)

theorem page797 : Range fixed 818496 1024 :=
  (((interval818496.append interval818624).append (interval818752.append interval818880)).append ((interval819008.append interval819136).append (interval819264.append interval819392)))

end Sic4.Anchor.Replay.GraphTrace
