import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 684353 through 685376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval684352 : Range fixed 684352 128 := verified_hot (by decide +kernel)
private theorem interval684480 : Range fixed 684480 128 := verified_hot (by decide +kernel)
private theorem interval684608 : Range fixed 684608 128 := verified_hot (by decide +kernel)
private theorem interval684736 : Range fixed 684736 128 := verified_hot (by decide +kernel)
private theorem interval684864 : Range fixed 684864 128 := verified_hot (by decide +kernel)
private theorem interval684992 : Range fixed 684992 128 := verified_hot (by decide +kernel)
private theorem interval685120 : Range fixed 685120 128 := verified_hot (by decide +kernel)
private theorem interval685248 : Range fixed 685248 128 := verified_hot (by decide +kernel)

theorem page666 : Range fixed 684352 1024 :=
  (((interval684352.append interval684480).append (interval684608.append interval684736)).append ((interval684864.append interval684992).append (interval685120.append interval685248)))

end Sic4.Anchor.Replay.GraphTrace
