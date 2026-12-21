import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 517441 through 518464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval517440 : Range fixed 517440 128 := verified_hot (by decide +kernel)
private theorem interval517568 : Range fixed 517568 128 := verified_hot (by decide +kernel)
private theorem interval517696 : Range fixed 517696 128 := verified_hot (by decide +kernel)
private theorem interval517824 : Range fixed 517824 128 := verified_hot (by decide +kernel)
private theorem interval517952 : Range fixed 517952 128 := verified_hot (by decide +kernel)
private theorem interval518080 : Range fixed 518080 128 := verified_hot (by decide +kernel)
private theorem interval518208 : Range fixed 518208 128 := verified_hot (by decide +kernel)
private theorem interval518336 : Range fixed 518336 128 := verified_hot (by decide +kernel)

theorem page503 : Range fixed 517440 1024 :=
  (((interval517440.append interval517568).append (interval517696.append interval517824)).append ((interval517952.append interval518080).append (interval518208.append interval518336)))

end Sic4.Anchor.Replay.GraphTrace
