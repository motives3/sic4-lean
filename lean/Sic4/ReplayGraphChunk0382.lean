import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 393537 through 394560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval393536 : Range fixed 393536 128 := verified_hot (by decide +kernel)
private theorem interval393664 : Range fixed 393664 128 := verified_hot (by decide +kernel)
private theorem interval393792 : Range fixed 393792 128 := verified_hot (by decide +kernel)
private theorem interval393920 : Range fixed 393920 128 := verified_hot (by decide +kernel)
private theorem interval394048 : Range fixed 394048 128 := verified_hot (by decide +kernel)
private theorem interval394176 : Range fixed 394176 128 := verified_hot (by decide +kernel)
private theorem interval394304 : Range fixed 394304 128 := verified_hot (by decide +kernel)
private theorem interval394432 : Range fixed 394432 128 := verified_hot (by decide +kernel)

theorem page382 : Range fixed 393536 1024 :=
  (((interval393536.append interval393664).append (interval393792.append interval393920)).append ((interval394048.append interval394176).append (interval394304.append interval394432)))

end Sic4.Anchor.Replay.GraphTrace
