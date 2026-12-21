import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 602433 through 603456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval602432 : Range fixed 602432 128 := verified_hot (by decide +kernel)
private theorem interval602560 : Range fixed 602560 128 := verified_hot (by decide +kernel)
private theorem interval602688 : Range fixed 602688 128 := verified_hot (by decide +kernel)
private theorem interval602816 : Range fixed 602816 128 := verified_hot (by decide +kernel)
private theorem interval602944 : Range fixed 602944 128 := verified_hot (by decide +kernel)
private theorem interval603072 : Range fixed 603072 128 := verified_hot (by decide +kernel)
private theorem interval603200 : Range fixed 603200 128 := verified_hot (by decide +kernel)
private theorem interval603328 : Range fixed 603328 128 := verified_hot (by decide +kernel)

theorem page586 : Range fixed 602432 1024 :=
  (((interval602432.append interval602560).append (interval602688.append interval602816)).append ((interval602944.append interval603072).append (interval603200.append interval603328)))

end Sic4.Anchor.Replay.GraphTrace
