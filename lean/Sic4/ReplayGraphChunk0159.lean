import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 165185 through 166208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval165184 : Range fixed 165184 128 := verified_hot (by decide +kernel)
private theorem interval165312 : Range fixed 165312 128 := verified_hot (by decide +kernel)
private theorem interval165440 : Range fixed 165440 128 := verified_hot (by decide +kernel)
private theorem interval165568 : Range fixed 165568 128 := verified_hot (by decide +kernel)
private theorem interval165696 : Range fixed 165696 128 := verified_hot (by decide +kernel)
private theorem interval165824 : Range fixed 165824 128 := verified_hot (by decide +kernel)
private theorem interval165952 : Range fixed 165952 128 := verified_hot (by decide +kernel)
private theorem interval166080 : Range fixed 166080 128 := verified_hot (by decide +kernel)

theorem page159 : Range fixed 165184 1024 :=
  (((interval165184.append interval165312).append (interval165440.append interval165568)).append ((interval165696.append interval165824).append (interval165952.append interval166080)))

end Sic4.Anchor.Replay.GraphTrace
