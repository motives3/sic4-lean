import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 460097 through 461120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval460096 : Range fixed 460096 128 := verified_hot (by decide +kernel)
private theorem interval460224 : Range fixed 460224 128 := verified_hot (by decide +kernel)
private theorem interval460352 : Range fixed 460352 128 := verified_hot (by decide +kernel)
private theorem interval460480 : Range fixed 460480 128 := verified_hot (by decide +kernel)
private theorem interval460608 : Range fixed 460608 128 := verified_hot (by decide +kernel)
private theorem interval460736 : Range fixed 460736 128 := verified_hot (by decide +kernel)
private theorem interval460864 : Range fixed 460864 128 := verified_hot (by decide +kernel)
private theorem interval460992 : Range fixed 460992 128 := verified_hot (by decide +kernel)

theorem page447 : Range fixed 460096 1024 :=
  (((interval460096.append interval460224).append (interval460352.append interval460480)).append ((interval460608.append interval460736).append (interval460864.append interval460992)))

end Sic4.Anchor.Replay.GraphTrace
