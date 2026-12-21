import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 73025 through 74048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval73024 : Range fixed 73024 128 := verified_hot (by decide +kernel)
private theorem interval73152 : Range fixed 73152 128 := verified_hot (by decide +kernel)
private theorem interval73280 : Range fixed 73280 128 := verified_hot (by decide +kernel)
private theorem interval73408 : Range fixed 73408 128 := verified_hot (by decide +kernel)
private theorem interval73536 : Range fixed 73536 128 := verified_hot (by decide +kernel)
private theorem interval73664 : Range fixed 73664 128 := verified_hot (by decide +kernel)
private theorem interval73792 : Range fixed 73792 128 := verified_hot (by decide +kernel)
private theorem interval73920 : Range fixed 73920 128 := verified_hot (by decide +kernel)

theorem page69 : Range fixed 73024 1024 :=
  (((interval73024.append interval73152).append (interval73280.append interval73408)).append ((interval73536.append interval73664).append (interval73792.append interval73920)))

end Sic4.Anchor.Replay.GraphTrace
