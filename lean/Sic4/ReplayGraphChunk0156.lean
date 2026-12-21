import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 162113 through 163136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval162112 : Range fixed 162112 128 := verified_hot (by decide +kernel)
private theorem interval162240 : Range fixed 162240 128 := verified_hot (by decide +kernel)
private theorem interval162368 : Range fixed 162368 128 := verified_hot (by decide +kernel)
private theorem interval162496 : Range fixed 162496 128 := verified_hot (by decide +kernel)
private theorem interval162624 : Range fixed 162624 128 := verified_hot (by decide +kernel)
private theorem interval162752 : Range fixed 162752 128 := verified_hot (by decide +kernel)
private theorem interval162880 : Range fixed 162880 128 := verified_hot (by decide +kernel)
private theorem interval163008 : Range fixed 163008 128 := verified_hot (by decide +kernel)

theorem page156 : Range fixed 162112 1024 :=
  (((interval162112.append interval162240).append (interval162368.append interval162496)).append ((interval162624.append interval162752).append (interval162880.append interval163008)))

end Sic4.Anchor.Replay.GraphTrace
