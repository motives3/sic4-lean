import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 516417 through 517440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval516416 : Range fixed 516416 128 := verified_hot (by decide +kernel)
private theorem interval516544 : Range fixed 516544 128 := verified_hot (by decide +kernel)
private theorem interval516672 : Range fixed 516672 128 := verified_hot (by decide +kernel)
private theorem interval516800 : Range fixed 516800 128 := verified_hot (by decide +kernel)
private theorem interval516928 : Range fixed 516928 128 := verified_hot (by decide +kernel)
private theorem interval517056 : Range fixed 517056 128 := verified_hot (by decide +kernel)
private theorem interval517184 : Range fixed 517184 128 := verified_hot (by decide +kernel)
private theorem interval517312 : Range fixed 517312 128 := verified_hot (by decide +kernel)

theorem page502 : Range fixed 516416 1024 :=
  (((interval516416.append interval516544).append (interval516672.append interval516800)).append ((interval516928.append interval517056).append (interval517184.append interval517312)))

end Sic4.Anchor.Replay.GraphTrace
