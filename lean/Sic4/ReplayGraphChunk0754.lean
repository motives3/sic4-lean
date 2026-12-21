import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 774465 through 775488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval774464 : Range fixed 774464 128 := verified_hot (by decide +kernel)
private theorem interval774592 : Range fixed 774592 128 := verified_hot (by decide +kernel)
private theorem interval774720 : Range fixed 774720 128 := verified_hot (by decide +kernel)
private theorem interval774848 : Range fixed 774848 128 := verified_hot (by decide +kernel)
private theorem interval774976 : Range fixed 774976 128 := verified_hot (by decide +kernel)
private theorem interval775104 : Range fixed 775104 128 := verified_hot (by decide +kernel)
private theorem interval775232 : Range fixed 775232 128 := verified_hot (by decide +kernel)
private theorem interval775360 : Range fixed 775360 128 := verified_hot (by decide +kernel)

theorem page754 : Range fixed 774464 1024 :=
  (((interval774464.append interval774592).append (interval774720.append interval774848)).append ((interval774976.append interval775104).append (interval775232.append interval775360)))

end Sic4.Anchor.Replay.GraphTrace
