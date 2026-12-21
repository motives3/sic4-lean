import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 702785 through 703808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval702784 : Range fixed 702784 128 := verified_hot (by decide +kernel)
private theorem interval702912 : Range fixed 702912 128 := verified_hot (by decide +kernel)
private theorem interval703040 : Range fixed 703040 128 := verified_hot (by decide +kernel)
private theorem interval703168 : Range fixed 703168 128 := verified_hot (by decide +kernel)
private theorem interval703296 : Range fixed 703296 128 := verified_hot (by decide +kernel)
private theorem interval703424 : Range fixed 703424 128 := verified_hot (by decide +kernel)
private theorem interval703552 : Range fixed 703552 128 := verified_hot (by decide +kernel)
private theorem interval703680 : Range fixed 703680 128 := verified_hot (by decide +kernel)

theorem page684 : Range fixed 702784 1024 :=
  (((interval702784.append interval702912).append (interval703040.append interval703168)).append ((interval703296.append interval703424).append (interval703552.append interval703680)))

end Sic4.Anchor.Replay.GraphTrace
