import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1070401 through 1071424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1070400 : Range fixed 1070400 128 := verified_hot (by decide +kernel)
private theorem interval1070528 : Range fixed 1070528 128 := verified_hot (by decide +kernel)
private theorem interval1070656 : Range fixed 1070656 128 := verified_hot (by decide +kernel)
private theorem interval1070784 : Range fixed 1070784 128 := verified_hot (by decide +kernel)
private theorem interval1070912 : Range fixed 1070912 128 := verified_hot (by decide +kernel)
private theorem interval1071040 : Range fixed 1071040 128 := verified_hot (by decide +kernel)
private theorem interval1071168 : Range fixed 1071168 128 := verified_hot (by decide +kernel)
private theorem interval1071296 : Range fixed 1071296 128 := verified_hot (by decide +kernel)

theorem page1043 : Range fixed 1070400 1024 :=
  (((interval1070400.append interval1070528).append (interval1070656.append interval1070784)).append ((interval1070912.append interval1071040).append (interval1071168.append interval1071296)))

end Sic4.Anchor.Replay.GraphTrace
