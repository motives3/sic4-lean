import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 218433 through 219456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval218432 : Range fixed 218432 128 := verified_hot (by decide +kernel)
private theorem interval218560 : Range fixed 218560 128 := verified_hot (by decide +kernel)
private theorem interval218688 : Range fixed 218688 128 := verified_hot (by decide +kernel)
private theorem interval218816 : Range fixed 218816 128 := verified_hot (by decide +kernel)
private theorem interval218944 : Range fixed 218944 128 := verified_hot (by decide +kernel)
private theorem interval219072 : Range fixed 219072 128 := verified_hot (by decide +kernel)
private theorem interval219200 : Range fixed 219200 128 := verified_hot (by decide +kernel)
private theorem interval219328 : Range fixed 219328 128 := verified_hot (by decide +kernel)

theorem page211 : Range fixed 218432 1024 :=
  (((interval218432.append interval218560).append (interval218688.append interval218816)).append ((interval218944.append interval219072).append (interval219200.append interval219328)))

end Sic4.Anchor.Replay.GraphTrace
