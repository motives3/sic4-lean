import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 264513 through 265536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval264512 : Range fixed 264512 128 := verified_hot (by decide +kernel)
private theorem interval264640 : Range fixed 264640 128 := verified_hot (by decide +kernel)
private theorem interval264768 : Range fixed 264768 128 := verified_hot (by decide +kernel)
private theorem interval264896 : Range fixed 264896 128 := verified_hot (by decide +kernel)
private theorem interval265024 : Range fixed 265024 128 := verified_hot (by decide +kernel)
private theorem interval265152 : Range fixed 265152 128 := verified_hot (by decide +kernel)
private theorem interval265280 : Range fixed 265280 128 := verified_hot (by decide +kernel)
private theorem interval265408 : Range fixed 265408 128 := verified_hot (by decide +kernel)

theorem page256 : Range fixed 264512 1024 :=
  (((interval264512.append interval264640).append (interval264768.append interval264896)).append ((interval265024.append interval265152).append (interval265280.append interval265408)))

end Sic4.Anchor.Replay.GraphTrace
