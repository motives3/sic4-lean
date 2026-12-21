import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 823617 through 824640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval823616 : Range fixed 823616 128 := verified_hot (by decide +kernel)
private theorem interval823744 : Range fixed 823744 128 := verified_hot (by decide +kernel)
private theorem interval823872 : Range fixed 823872 128 := verified_hot (by decide +kernel)
private theorem interval824000 : Range fixed 824000 128 := verified_hot (by decide +kernel)
private theorem interval824128 : Range fixed 824128 128 := verified_hot (by decide +kernel)
private theorem interval824256 : Range fixed 824256 128 := verified_hot (by decide +kernel)
private theorem interval824384 : Range fixed 824384 128 := verified_hot (by decide +kernel)
private theorem interval824512 : Range fixed 824512 128 := verified_hot (by decide +kernel)

theorem page802 : Range fixed 823616 1024 :=
  (((interval823616.append interval823744).append (interval823872.append interval824000)).append ((interval824128.append interval824256).append (interval824384.append interval824512)))

end Sic4.Anchor.Replay.GraphTrace
