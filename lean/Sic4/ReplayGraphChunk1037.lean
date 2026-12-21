import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1064257 through 1065280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1064256 : Range fixed 1064256 128 := verified_hot (by decide +kernel)
private theorem interval1064384 : Range fixed 1064384 128 := verified_hot (by decide +kernel)
private theorem interval1064512 : Range fixed 1064512 128 := verified_hot (by decide +kernel)
private theorem interval1064640 : Range fixed 1064640 128 := verified_hot (by decide +kernel)
private theorem interval1064768 : Range fixed 1064768 128 := verified_hot (by decide +kernel)
private theorem interval1064896 : Range fixed 1064896 128 := verified_hot (by decide +kernel)
private theorem interval1065024 : Range fixed 1065024 128 := verified_hot (by decide +kernel)
private theorem interval1065152 : Range fixed 1065152 128 := verified_hot (by decide +kernel)

theorem page1037 : Range fixed 1064256 1024 :=
  (((interval1064256.append interval1064384).append (interval1064512.append interval1064640)).append ((interval1064768.append interval1064896).append (interval1065024.append interval1065152)))

end Sic4.Anchor.Replay.GraphTrace
