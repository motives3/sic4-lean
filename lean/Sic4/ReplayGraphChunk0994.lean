import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1020225 through 1021248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1020224 : Range fixed 1020224 128 := verified_hot (by decide +kernel)
private theorem interval1020352 : Range fixed 1020352 128 := verified_hot (by decide +kernel)
private theorem interval1020480 : Range fixed 1020480 128 := verified_hot (by decide +kernel)
private theorem interval1020608 : Range fixed 1020608 128 := verified_hot (by decide +kernel)
private theorem interval1020736 : Range fixed 1020736 128 := verified_hot (by decide +kernel)
private theorem interval1020864 : Range fixed 1020864 128 := verified_hot (by decide +kernel)
private theorem interval1020992 : Range fixed 1020992 128 := verified_hot (by decide +kernel)
private theorem interval1021120 : Range fixed 1021120 128 := verified_hot (by decide +kernel)

theorem page994 : Range fixed 1020224 1024 :=
  (((interval1020224.append interval1020352).append (interval1020480.append interval1020608)).append ((interval1020736.append interval1020864).append (interval1020992.append interval1021120)))

end Sic4.Anchor.Replay.GraphTrace
