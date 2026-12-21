import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 402753 through 403776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval402752 : Range fixed 402752 128 := verified_hot (by decide +kernel)
private theorem interval402880 : Range fixed 402880 128 := verified_hot (by decide +kernel)
private theorem interval403008 : Range fixed 403008 128 := verified_hot (by decide +kernel)
private theorem interval403136 : Range fixed 403136 128 := verified_hot (by decide +kernel)
private theorem interval403264 : Range fixed 403264 128 := verified_hot (by decide +kernel)
private theorem interval403392 : Range fixed 403392 128 := verified_hot (by decide +kernel)
private theorem interval403520 : Range fixed 403520 128 := verified_hot (by decide +kernel)
private theorem interval403648 : Range fixed 403648 128 := verified_hot (by decide +kernel)

theorem page391 : Range fixed 402752 1024 :=
  (((interval402752.append interval402880).append (interval403008.append interval403136)).append ((interval403264.append interval403392).append (interval403520.append interval403648)))

end Sic4.Anchor.Replay.GraphTrace
