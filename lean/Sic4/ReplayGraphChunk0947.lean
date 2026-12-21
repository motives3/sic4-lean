import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 972097 through 973120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval972096 : Range fixed 972096 128 := verified_hot (by decide +kernel)
private theorem interval972224 : Range fixed 972224 128 := verified_hot (by decide +kernel)
private theorem interval972352 : Range fixed 972352 128 := verified_hot (by decide +kernel)
private theorem interval972480 : Range fixed 972480 128 := verified_hot (by decide +kernel)
private theorem interval972608 : Range fixed 972608 128 := verified_hot (by decide +kernel)
private theorem interval972736 : Range fixed 972736 128 := verified_hot (by decide +kernel)
private theorem interval972864 : Range fixed 972864 128 := verified_hot (by decide +kernel)
private theorem interval972992 : Range fixed 972992 128 := verified_hot (by decide +kernel)

theorem page947 : Range fixed 972096 1024 :=
  (((interval972096.append interval972224).append (interval972352.append interval972480)).append ((interval972608.append interval972736).append (interval972864.append interval972992)))

end Sic4.Anchor.Replay.GraphTrace
