import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 930113 through 931136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval930112 : Range fixed 930112 128 := verified_hot (by decide +kernel)
private theorem interval930240 : Range fixed 930240 128 := verified_hot (by decide +kernel)
private theorem interval930368 : Range fixed 930368 128 := verified_hot (by decide +kernel)
private theorem interval930496 : Range fixed 930496 128 := verified_hot (by decide +kernel)
private theorem interval930624 : Range fixed 930624 128 := verified_hot (by decide +kernel)
private theorem interval930752 : Range fixed 930752 128 := verified_hot (by decide +kernel)
private theorem interval930880 : Range fixed 930880 128 := verified_hot (by decide +kernel)
private theorem interval931008 : Range fixed 931008 128 := verified_hot (by decide +kernel)

theorem page906 : Range fixed 930112 1024 :=
  (((interval930112.append interval930240).append (interval930368.append interval930496)).append ((interval930624.append interval930752).append (interval930880.append interval931008)))

end Sic4.Anchor.Replay.GraphTrace
