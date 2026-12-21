import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 219457 through 220480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval219456 : Range fixed 219456 128 := verified_hot (by decide +kernel)
private theorem interval219584 : Range fixed 219584 128 := verified_hot (by decide +kernel)
private theorem interval219712 : Range fixed 219712 128 := verified_hot (by decide +kernel)
private theorem interval219840 : Range fixed 219840 128 := verified_hot (by decide +kernel)
private theorem interval219968 : Range fixed 219968 128 := verified_hot (by decide +kernel)
private theorem interval220096 : Range fixed 220096 128 := verified_hot (by decide +kernel)
private theorem interval220224 : Range fixed 220224 128 := verified_hot (by decide +kernel)
private theorem interval220352 : Range fixed 220352 128 := verified_hot (by decide +kernel)

theorem page212 : Range fixed 219456 1024 :=
  (((interval219456.append interval219584).append (interval219712.append interval219840)).append ((interval219968.append interval220096).append (interval220224.append interval220352)))

end Sic4.Anchor.Replay.GraphTrace
