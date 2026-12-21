import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 235841 through 236864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval235840 : Range fixed 235840 128 := verified_hot (by decide +kernel)
private theorem interval235968 : Range fixed 235968 128 := verified_hot (by decide +kernel)
private theorem interval236096 : Range fixed 236096 128 := verified_hot (by decide +kernel)
private theorem interval236224 : Range fixed 236224 128 := verified_hot (by decide +kernel)
private theorem interval236352 : Range fixed 236352 128 := verified_hot (by decide +kernel)
private theorem interval236480 : Range fixed 236480 128 := verified_hot (by decide +kernel)
private theorem interval236608 : Range fixed 236608 128 := verified_hot (by decide +kernel)
private theorem interval236736 : Range fixed 236736 128 := verified_hot (by decide +kernel)

theorem page228 : Range fixed 235840 1024 :=
  (((interval235840.append interval235968).append (interval236096.append interval236224)).append ((interval236352.append interval236480).append (interval236608.append interval236736)))

end Sic4.Anchor.Replay.GraphTrace
