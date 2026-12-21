import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 149825 through 150848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval149824 : Range fixed 149824 128 := verified_hot (by decide +kernel)
private theorem interval149952 : Range fixed 149952 128 := verified_hot (by decide +kernel)
private theorem interval150080 : Range fixed 150080 128 := verified_hot (by decide +kernel)
private theorem interval150208 : Range fixed 150208 128 := verified_hot (by decide +kernel)
private theorem interval150336 : Range fixed 150336 128 := verified_hot (by decide +kernel)
private theorem interval150464 : Range fixed 150464 128 := verified_hot (by decide +kernel)
private theorem interval150592 : Range fixed 150592 128 := verified_hot (by decide +kernel)
private theorem interval150720 : Range fixed 150720 128 := verified_hot (by decide +kernel)

theorem page144 : Range fixed 149824 1024 :=
  (((interval149824.append interval149952).append (interval150080.append interval150208)).append ((interval150336.append interval150464).append (interval150592.append interval150720)))

end Sic4.Anchor.Replay.GraphTrace
