import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 716097 through 717120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval716096 : Range fixed 716096 128 := verified_hot (by decide +kernel)
private theorem interval716224 : Range fixed 716224 128 := verified_hot (by decide +kernel)
private theorem interval716352 : Range fixed 716352 128 := verified_hot (by decide +kernel)
private theorem interval716480 : Range fixed 716480 128 := verified_hot (by decide +kernel)
private theorem interval716608 : Range fixed 716608 128 := verified_hot (by decide +kernel)
private theorem interval716736 : Range fixed 716736 128 := verified_hot (by decide +kernel)
private theorem interval716864 : Range fixed 716864 128 := verified_hot (by decide +kernel)
private theorem interval716992 : Range fixed 716992 128 := verified_hot (by decide +kernel)

theorem page697 : Range fixed 716096 1024 :=
  (((interval716096.append interval716224).append (interval716352.append interval716480)).append ((interval716608.append interval716736).append (interval716864.append interval716992)))

end Sic4.Anchor.Replay.GraphTrace
