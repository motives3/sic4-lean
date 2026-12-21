import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 372033 through 373056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval372032 : Range fixed 372032 128 := verified_hot (by decide +kernel)
private theorem interval372160 : Range fixed 372160 128 := verified_hot (by decide +kernel)
private theorem interval372288 : Range fixed 372288 128 := verified_hot (by decide +kernel)
private theorem interval372416 : Range fixed 372416 128 := verified_hot (by decide +kernel)
private theorem interval372544 : Range fixed 372544 128 := verified_hot (by decide +kernel)
private theorem interval372672 : Range fixed 372672 128 := verified_hot (by decide +kernel)
private theorem interval372800 : Range fixed 372800 128 := verified_hot (by decide +kernel)
private theorem interval372928 : Range fixed 372928 128 := verified_hot (by decide +kernel)

theorem page361 : Range fixed 372032 1024 :=
  (((interval372032.append interval372160).append (interval372288.append interval372416)).append ((interval372544.append interval372672).append (interval372800.append interval372928)))

end Sic4.Anchor.Replay.GraphTrace
