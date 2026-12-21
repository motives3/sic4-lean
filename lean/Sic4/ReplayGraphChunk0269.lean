import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 277825 through 278848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval277824 : Range fixed 277824 128 := verified_hot (by decide +kernel)
private theorem interval277952 : Range fixed 277952 128 := verified_hot (by decide +kernel)
private theorem interval278080 : Range fixed 278080 128 := verified_hot (by decide +kernel)
private theorem interval278208 : Range fixed 278208 128 := verified_hot (by decide +kernel)
private theorem interval278336 : Range fixed 278336 128 := verified_hot (by decide +kernel)
private theorem interval278464 : Range fixed 278464 128 := verified_hot (by decide +kernel)
private theorem interval278592 : Range fixed 278592 128 := verified_hot (by decide +kernel)
private theorem interval278720 : Range fixed 278720 128 := verified_hot (by decide +kernel)

theorem page269 : Range fixed 277824 1024 :=
  (((interval277824.append interval277952).append (interval278080.append interval278208)).append ((interval278336.append interval278464).append (interval278592.append interval278720)))

end Sic4.Anchor.Replay.GraphTrace
