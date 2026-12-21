import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 329025 through 330048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval329024 : Range fixed 329024 128 := verified_hot (by decide +kernel)
private theorem interval329152 : Range fixed 329152 128 := verified_hot (by decide +kernel)
private theorem interval329280 : Range fixed 329280 128 := verified_hot (by decide +kernel)
private theorem interval329408 : Range fixed 329408 128 := verified_hot (by decide +kernel)
private theorem interval329536 : Range fixed 329536 128 := verified_hot (by decide +kernel)
private theorem interval329664 : Range fixed 329664 128 := verified_hot (by decide +kernel)
private theorem interval329792 : Range fixed 329792 128 := verified_hot (by decide +kernel)
private theorem interval329920 : Range fixed 329920 128 := verified_hot (by decide +kernel)

theorem page319 : Range fixed 329024 1024 :=
  (((interval329024.append interval329152).append (interval329280.append interval329408)).append ((interval329536.append interval329664).append (interval329792.append interval329920)))

end Sic4.Anchor.Replay.GraphTrace
