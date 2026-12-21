import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 759105 through 760128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval759104 : Range fixed 759104 128 := verified_hot (by decide +kernel)
private theorem interval759232 : Range fixed 759232 128 := verified_hot (by decide +kernel)
private theorem interval759360 : Range fixed 759360 128 := verified_hot (by decide +kernel)
private theorem interval759488 : Range fixed 759488 128 := verified_hot (by decide +kernel)
private theorem interval759616 : Range fixed 759616 128 := verified_hot (by decide +kernel)
private theorem interval759744 : Range fixed 759744 128 := verified_hot (by decide +kernel)
private theorem interval759872 : Range fixed 759872 128 := verified_hot (by decide +kernel)
private theorem interval760000 : Range fixed 760000 128 := verified_hot (by decide +kernel)

theorem page739 : Range fixed 759104 1024 :=
  (((interval759104.append interval759232).append (interval759360.append interval759488)).append ((interval759616.append interval759744).append (interval759872.append interval760000)))

end Sic4.Anchor.Replay.GraphTrace
