import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1024321 through 1025344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1024320 : Range fixed 1024320 128 := verified_hot (by decide +kernel)
private theorem interval1024448 : Range fixed 1024448 128 := verified_hot (by decide +kernel)
private theorem interval1024576 : Range fixed 1024576 128 := verified_hot (by decide +kernel)
private theorem interval1024704 : Range fixed 1024704 128 := verified_hot (by decide +kernel)
private theorem interval1024832 : Range fixed 1024832 128 := verified_hot (by decide +kernel)
private theorem interval1024960 : Range fixed 1024960 128 := verified_hot (by decide +kernel)
private theorem interval1025088 : Range fixed 1025088 128 := verified_hot (by decide +kernel)
private theorem interval1025216 : Range fixed 1025216 128 := verified_hot (by decide +kernel)

theorem page998 : Range fixed 1024320 1024 :=
  (((interval1024320.append interval1024448).append (interval1024576.append interval1024704)).append ((interval1024832.append interval1024960).append (interval1025088.append interval1025216)))

end Sic4.Anchor.Replay.GraphTrace
