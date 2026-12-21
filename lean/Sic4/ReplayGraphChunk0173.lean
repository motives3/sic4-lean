import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 179521 through 180544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval179520 : Range fixed 179520 128 := verified_hot (by decide +kernel)
private theorem interval179648 : Range fixed 179648 128 := verified_hot (by decide +kernel)
private theorem interval179776 : Range fixed 179776 128 := verified_hot (by decide +kernel)
private theorem interval179904 : Range fixed 179904 128 := verified_hot (by decide +kernel)
private theorem interval180032 : Range fixed 180032 128 := verified_hot (by decide +kernel)
private theorem interval180160 : Range fixed 180160 128 := verified_hot (by decide +kernel)
private theorem interval180288 : Range fixed 180288 128 := verified_hot (by decide +kernel)
private theorem interval180416 : Range fixed 180416 128 := verified_hot (by decide +kernel)

theorem page173 : Range fixed 179520 1024 :=
  (((interval179520.append interval179648).append (interval179776.append interval179904)).append ((interval180032.append interval180160).append (interval180288.append interval180416)))

end Sic4.Anchor.Replay.GraphTrace
