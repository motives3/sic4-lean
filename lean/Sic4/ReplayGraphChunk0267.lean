import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 275777 through 276800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval275776 : Range fixed 275776 128 := verified_hot (by decide +kernel)
private theorem interval275904 : Range fixed 275904 128 := verified_hot (by decide +kernel)
private theorem interval276032 : Range fixed 276032 128 := verified_hot (by decide +kernel)
private theorem interval276160 : Range fixed 276160 128 := verified_hot (by decide +kernel)
private theorem interval276288 : Range fixed 276288 128 := verified_hot (by decide +kernel)
private theorem interval276416 : Range fixed 276416 128 := verified_hot (by decide +kernel)
private theorem interval276544 : Range fixed 276544 128 := verified_hot (by decide +kernel)
private theorem interval276672 : Range fixed 276672 128 := verified_hot (by decide +kernel)

theorem page267 : Range fixed 275776 1024 :=
  (((interval275776.append interval275904).append (interval276032.append interval276160)).append ((interval276288.append interval276416).append (interval276544.append interval276672)))

end Sic4.Anchor.Replay.GraphTrace
