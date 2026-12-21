import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1061185 through 1062208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1061184 : Range fixed 1061184 128 := verified_hot (by decide +kernel)
private theorem interval1061312 : Range fixed 1061312 128 := verified_hot (by decide +kernel)
private theorem interval1061440 : Range fixed 1061440 128 := verified_hot (by decide +kernel)
private theorem interval1061568 : Range fixed 1061568 128 := verified_hot (by decide +kernel)
private theorem interval1061696 : Range fixed 1061696 128 := verified_hot (by decide +kernel)
private theorem interval1061824 : Range fixed 1061824 128 := verified_hot (by decide +kernel)
private theorem interval1061952 : Range fixed 1061952 128 := verified_hot (by decide +kernel)
private theorem interval1062080 : Range fixed 1062080 128 := verified_hot (by decide +kernel)

theorem page1034 : Range fixed 1061184 1024 :=
  (((interval1061184.append interval1061312).append (interval1061440.append interval1061568)).append ((interval1061696.append interval1061824).append (interval1061952.append interval1062080)))

end Sic4.Anchor.Replay.GraphTrace
