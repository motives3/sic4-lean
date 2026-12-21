import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 620865 through 621888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval620864 : Range fixed 620864 128 := verified_hot (by decide +kernel)
private theorem interval620992 : Range fixed 620992 128 := verified_hot (by decide +kernel)
private theorem interval621120 : Range fixed 621120 128 := verified_hot (by decide +kernel)
private theorem interval621248 : Range fixed 621248 128 := verified_hot (by decide +kernel)
private theorem interval621376 : Range fixed 621376 128 := verified_hot (by decide +kernel)
private theorem interval621504 : Range fixed 621504 128 := verified_hot (by decide +kernel)
private theorem interval621632 : Range fixed 621632 128 := verified_hot (by decide +kernel)
private theorem interval621760 : Range fixed 621760 128 := verified_hot (by decide +kernel)

theorem page604 : Range fixed 620864 1024 :=
  (((interval620864.append interval620992).append (interval621120.append interval621248)).append ((interval621376.append interval621504).append (interval621632.append interval621760)))

end Sic4.Anchor.Replay.GraphTrace
