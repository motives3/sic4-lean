import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 628033 through 629056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval628032 : Range fixed 628032 128 := verified_hot (by decide +kernel)
private theorem interval628160 : Range fixed 628160 128 := verified_hot (by decide +kernel)
private theorem interval628288 : Range fixed 628288 128 := verified_hot (by decide +kernel)
private theorem interval628416 : Range fixed 628416 128 := verified_hot (by decide +kernel)
private theorem interval628544 : Range fixed 628544 128 := verified_hot (by decide +kernel)
private theorem interval628672 : Range fixed 628672 128 := verified_hot (by decide +kernel)
private theorem interval628800 : Range fixed 628800 128 := verified_hot (by decide +kernel)
private theorem interval628928 : Range fixed 628928 128 := verified_hot (by decide +kernel)

theorem page611 : Range fixed 628032 1024 :=
  (((interval628032.append interval628160).append (interval628288.append interval628416)).append ((interval628544.append interval628672).append (interval628800.append interval628928)))

end Sic4.Anchor.Replay.GraphTrace
