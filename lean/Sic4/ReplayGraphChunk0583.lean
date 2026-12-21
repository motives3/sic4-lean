import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 599361 through 600384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval599360 : Range fixed 599360 128 := verified_hot (by decide +kernel)
private theorem interval599488 : Range fixed 599488 128 := verified_hot (by decide +kernel)
private theorem interval599616 : Range fixed 599616 128 := verified_hot (by decide +kernel)
private theorem interval599744 : Range fixed 599744 128 := verified_hot (by decide +kernel)
private theorem interval599872 : Range fixed 599872 128 := verified_hot (by decide +kernel)
private theorem interval600000 : Range fixed 600000 128 := verified_hot (by decide +kernel)
private theorem interval600128 : Range fixed 600128 128 := verified_hot (by decide +kernel)
private theorem interval600256 : Range fixed 600256 128 := verified_hot (by decide +kernel)

theorem page583 : Range fixed 599360 1024 :=
  (((interval599360.append interval599488).append (interval599616.append interval599744)).append ((interval599872.append interval600000).append (interval600128.append interval600256)))

end Sic4.Anchor.Replay.GraphTrace
