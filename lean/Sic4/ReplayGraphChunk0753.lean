import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 773441 through 774464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval773440 : Range fixed 773440 128 := verified_hot (by decide +kernel)
private theorem interval773568 : Range fixed 773568 128 := verified_hot (by decide +kernel)
private theorem interval773696 : Range fixed 773696 128 := verified_hot (by decide +kernel)
private theorem interval773824 : Range fixed 773824 128 := verified_hot (by decide +kernel)
private theorem interval773952 : Range fixed 773952 128 := verified_hot (by decide +kernel)
private theorem interval774080 : Range fixed 774080 128 := verified_hot (by decide +kernel)
private theorem interval774208 : Range fixed 774208 128 := verified_hot (by decide +kernel)
private theorem interval774336 : Range fixed 774336 128 := verified_hot (by decide +kernel)

theorem page753 : Range fixed 773440 1024 :=
  (((interval773440.append interval773568).append (interval773696.append interval773824)).append ((interval773952.append interval774080).append (interval774208.append interval774336)))

end Sic4.Anchor.Replay.GraphTrace
