import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1031489 through 1032512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1031488 : Range fixed 1031488 128 := verified_hot (by decide +kernel)
private theorem interval1031616 : Range fixed 1031616 128 := verified_hot (by decide +kernel)
private theorem interval1031744 : Range fixed 1031744 128 := verified_hot (by decide +kernel)
private theorem interval1031872 : Range fixed 1031872 128 := verified_hot (by decide +kernel)
private theorem interval1032000 : Range fixed 1032000 128 := verified_hot (by decide +kernel)
private theorem interval1032128 : Range fixed 1032128 128 := verified_hot (by decide +kernel)
private theorem interval1032256 : Range fixed 1032256 128 := verified_hot (by decide +kernel)
private theorem interval1032384 : Range fixed 1032384 128 := verified_hot (by decide +kernel)

theorem page1005 : Range fixed 1031488 1024 :=
  (((interval1031488.append interval1031616).append (interval1031744.append interval1031872)).append ((interval1032000.append interval1032128).append (interval1032256.append interval1032384)))

end Sic4.Anchor.Replay.GraphTrace
