import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 457025 through 458048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval457024 : Range fixed 457024 128 := verified_hot (by decide +kernel)
private theorem interval457152 : Range fixed 457152 128 := verified_hot (by decide +kernel)
private theorem interval457280 : Range fixed 457280 128 := verified_hot (by decide +kernel)
private theorem interval457408 : Range fixed 457408 128 := verified_hot (by decide +kernel)
private theorem interval457536 : Range fixed 457536 128 := verified_hot (by decide +kernel)
private theorem interval457664 : Range fixed 457664 128 := verified_hot (by decide +kernel)
private theorem interval457792 : Range fixed 457792 128 := verified_hot (by decide +kernel)
private theorem interval457920 : Range fixed 457920 128 := verified_hot (by decide +kernel)

theorem page444 : Range fixed 457024 1024 :=
  (((interval457024.append interval457152).append (interval457280.append interval457408)).append ((interval457536.append interval457664).append (interval457792.append interval457920)))

end Sic4.Anchor.Replay.GraphTrace
