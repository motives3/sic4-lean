import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 674113 through 675136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval674112 : Range fixed 674112 128 := verified_hot (by decide +kernel)
private theorem interval674240 : Range fixed 674240 128 := verified_hot (by decide +kernel)
private theorem interval674368 : Range fixed 674368 128 := verified_hot (by decide +kernel)
private theorem interval674496 : Range fixed 674496 128 := verified_hot (by decide +kernel)
private theorem interval674624 : Range fixed 674624 128 := verified_hot (by decide +kernel)
private theorem interval674752 : Range fixed 674752 128 := verified_hot (by decide +kernel)
private theorem interval674880 : Range fixed 674880 128 := verified_hot (by decide +kernel)
private theorem interval675008 : Range fixed 675008 128 := verified_hot (by decide +kernel)

theorem page656 : Range fixed 674112 1024 :=
  (((interval674112.append interval674240).append (interval674368.append interval674496)).append ((interval674624.append interval674752).append (interval674880.append interval675008)))

end Sic4.Anchor.Replay.GraphTrace
