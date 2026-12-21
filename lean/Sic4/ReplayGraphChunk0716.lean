import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 735553 through 736576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval735552 : Range fixed 735552 128 := verified_hot (by decide +kernel)
private theorem interval735680 : Range fixed 735680 128 := verified_hot (by decide +kernel)
private theorem interval735808 : Range fixed 735808 128 := verified_hot (by decide +kernel)
private theorem interval735936 : Range fixed 735936 128 := verified_hot (by decide +kernel)
private theorem interval736064 : Range fixed 736064 128 := verified_hot (by decide +kernel)
private theorem interval736192 : Range fixed 736192 128 := verified_hot (by decide +kernel)
private theorem interval736320 : Range fixed 736320 128 := verified_hot (by decide +kernel)
private theorem interval736448 : Range fixed 736448 128 := verified_hot (by decide +kernel)

theorem page716 : Range fixed 735552 1024 :=
  (((interval735552.append interval735680).append (interval735808.append interval735936)).append ((interval736064.append interval736192).append (interval736320.append interval736448)))

end Sic4.Anchor.Replay.GraphTrace
