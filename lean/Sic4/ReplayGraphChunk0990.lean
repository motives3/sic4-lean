import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1016129 through 1017152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1016128 : Range fixed 1016128 128 := verified_hot (by decide +kernel)
private theorem interval1016256 : Range fixed 1016256 128 := verified_hot (by decide +kernel)
private theorem interval1016384 : Range fixed 1016384 128 := verified_hot (by decide +kernel)
private theorem interval1016512 : Range fixed 1016512 128 := verified_hot (by decide +kernel)
private theorem interval1016640 : Range fixed 1016640 128 := verified_hot (by decide +kernel)
private theorem interval1016768 : Range fixed 1016768 128 := verified_hot (by decide +kernel)
private theorem interval1016896 : Range fixed 1016896 128 := verified_hot (by decide +kernel)
private theorem interval1017024 : Range fixed 1017024 128 := verified_hot (by decide +kernel)

theorem page990 : Range fixed 1016128 1024 :=
  (((interval1016128.append interval1016256).append (interval1016384.append interval1016512)).append ((interval1016640.append interval1016768).append (interval1016896.append interval1017024)))

end Sic4.Anchor.Replay.GraphTrace
