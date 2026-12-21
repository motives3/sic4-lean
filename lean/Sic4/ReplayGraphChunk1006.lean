import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1032513 through 1033536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1032512 : Range fixed 1032512 128 := verified_hot (by decide +kernel)
private theorem interval1032640 : Range fixed 1032640 128 := verified_hot (by decide +kernel)
private theorem interval1032768 : Range fixed 1032768 128 := verified_hot (by decide +kernel)
private theorem interval1032896 : Range fixed 1032896 128 := verified_hot (by decide +kernel)
private theorem interval1033024 : Range fixed 1033024 128 := verified_hot (by decide +kernel)
private theorem interval1033152 : Range fixed 1033152 128 := verified_hot (by decide +kernel)
private theorem interval1033280 : Range fixed 1033280 128 := verified_hot (by decide +kernel)
private theorem interval1033408 : Range fixed 1033408 128 := verified_hot (by decide +kernel)

theorem page1006 : Range fixed 1032512 1024 :=
  (((interval1032512.append interval1032640).append (interval1032768.append interval1032896)).append ((interval1033024.append interval1033152).append (interval1033280.append interval1033408)))

end Sic4.Anchor.Replay.GraphTrace
