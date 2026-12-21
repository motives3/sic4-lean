import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 914753 through 915776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval914752 : Range fixed 914752 128 := verified_hot (by decide +kernel)
private theorem interval914880 : Range fixed 914880 128 := verified_hot (by decide +kernel)
private theorem interval915008 : Range fixed 915008 128 := verified_hot (by decide +kernel)
private theorem interval915136 : Range fixed 915136 128 := verified_hot (by decide +kernel)
private theorem interval915264 : Range fixed 915264 128 := verified_hot (by decide +kernel)
private theorem interval915392 : Range fixed 915392 128 := verified_hot (by decide +kernel)
private theorem interval915520 : Range fixed 915520 128 := verified_hot (by decide +kernel)
private theorem interval915648 : Range fixed 915648 128 := verified_hot (by decide +kernel)

theorem page891 : Range fixed 914752 1024 :=
  (((interval914752.append interval914880).append (interval915008.append interval915136)).append ((interval915264.append interval915392).append (interval915520.append interval915648)))

end Sic4.Anchor.Replay.GraphTrace
