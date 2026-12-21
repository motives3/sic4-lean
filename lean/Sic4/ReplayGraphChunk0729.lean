import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 748865 through 749888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval748864 : Range fixed 748864 128 := verified_hot (by decide +kernel)
private theorem interval748992 : Range fixed 748992 128 := verified_hot (by decide +kernel)
private theorem interval749120 : Range fixed 749120 128 := verified_hot (by decide +kernel)
private theorem interval749248 : Range fixed 749248 128 := verified_hot (by decide +kernel)
private theorem interval749376 : Range fixed 749376 128 := verified_hot (by decide +kernel)
private theorem interval749504 : Range fixed 749504 128 := verified_hot (by decide +kernel)
private theorem interval749632 : Range fixed 749632 128 := verified_hot (by decide +kernel)
private theorem interval749760 : Range fixed 749760 128 := verified_hot (by decide +kernel)

theorem page729 : Range fixed 748864 1024 :=
  (((interval748864.append interval748992).append (interval749120.append interval749248)).append ((interval749376.append interval749504).append (interval749632.append interval749760)))

end Sic4.Anchor.Replay.GraphTrace
