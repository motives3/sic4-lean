import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 562497 through 563520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval562496 : Range fixed 562496 128 := verified_hot (by decide +kernel)
private theorem interval562624 : Range fixed 562624 128 := verified_hot (by decide +kernel)
private theorem interval562752 : Range fixed 562752 128 := verified_hot (by decide +kernel)
private theorem interval562880 : Range fixed 562880 128 := verified_hot (by decide +kernel)
private theorem interval563008 : Range fixed 563008 128 := verified_hot (by decide +kernel)
private theorem interval563136 : Range fixed 563136 128 := verified_hot (by decide +kernel)
private theorem interval563264 : Range fixed 563264 128 := verified_hot (by decide +kernel)
private theorem interval563392 : Range fixed 563392 128 := verified_hot (by decide +kernel)

theorem page547 : Range fixed 562496 1024 :=
  (((interval562496.append interval562624).append (interval562752.append interval562880)).append ((interval563008.append interval563136).append (interval563264.append interval563392)))

end Sic4.Anchor.Replay.GraphTrace
