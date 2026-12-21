import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 117057 through 118080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval117056 : Range fixed 117056 128 := verified_hot (by decide +kernel)
private theorem interval117184 : Range fixed 117184 128 := verified_hot (by decide +kernel)
private theorem interval117312 : Range fixed 117312 128 := verified_hot (by decide +kernel)
private theorem interval117440 : Range fixed 117440 128 := verified_hot (by decide +kernel)
private theorem interval117568 : Range fixed 117568 128 := verified_hot (by decide +kernel)
private theorem interval117696 : Range fixed 117696 128 := verified_hot (by decide +kernel)
private theorem interval117824 : Range fixed 117824 128 := verified_hot (by decide +kernel)
private theorem interval117952 : Range fixed 117952 128 := verified_hot (by decide +kernel)

theorem page112 : Range fixed 117056 1024 :=
  (((interval117056.append interval117184).append (interval117312.append interval117440)).append ((interval117568.append interval117696).append (interval117824.append interval117952)))

end Sic4.Anchor.Replay.GraphTrace
