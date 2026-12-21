import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1029441 through 1030464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1029440 : Range fixed 1029440 128 := verified_hot (by decide +kernel)
private theorem interval1029568 : Range fixed 1029568 128 := verified_hot (by decide +kernel)
private theorem interval1029696 : Range fixed 1029696 128 := verified_hot (by decide +kernel)
private theorem interval1029824 : Range fixed 1029824 128 := verified_hot (by decide +kernel)
private theorem interval1029952 : Range fixed 1029952 128 := verified_hot (by decide +kernel)
private theorem interval1030080 : Range fixed 1030080 128 := verified_hot (by decide +kernel)
private theorem interval1030208 : Range fixed 1030208 128 := verified_hot (by decide +kernel)
private theorem interval1030336 : Range fixed 1030336 128 := verified_hot (by decide +kernel)

theorem page1003 : Range fixed 1029440 1024 :=
  (((interval1029440.append interval1029568).append (interval1029696.append interval1029824)).append ((interval1029952.append interval1030080).append (interval1030208.append interval1030336)))

end Sic4.Anchor.Replay.GraphTrace
