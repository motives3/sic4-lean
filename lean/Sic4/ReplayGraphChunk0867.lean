import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 890177 through 891200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval890176 : Range fixed 890176 128 := verified_hot (by decide +kernel)
private theorem interval890304 : Range fixed 890304 128 := verified_hot (by decide +kernel)
private theorem interval890432 : Range fixed 890432 128 := verified_hot (by decide +kernel)
private theorem interval890560 : Range fixed 890560 128 := verified_hot (by decide +kernel)
private theorem interval890688 : Range fixed 890688 128 := verified_hot (by decide +kernel)
private theorem interval890816 : Range fixed 890816 128 := verified_hot (by decide +kernel)
private theorem interval890944 : Range fixed 890944 128 := verified_hot (by decide +kernel)
private theorem interval891072 : Range fixed 891072 128 := verified_hot (by decide +kernel)

theorem page867 : Range fixed 890176 1024 :=
  (((interval890176.append interval890304).append (interval890432.append interval890560)).append ((interval890688.append interval890816).append (interval890944.append interval891072)))

end Sic4.Anchor.Replay.GraphTrace
