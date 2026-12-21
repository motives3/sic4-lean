import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1033537 through 1034560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1033536 : Range fixed 1033536 128 := verified_hot (by decide +kernel)
private theorem interval1033664 : Range fixed 1033664 128 := verified_hot (by decide +kernel)
private theorem interval1033792 : Range fixed 1033792 128 := verified_hot (by decide +kernel)
private theorem interval1033920 : Range fixed 1033920 128 := verified_hot (by decide +kernel)
private theorem interval1034048 : Range fixed 1034048 128 := verified_hot (by decide +kernel)
private theorem interval1034176 : Range fixed 1034176 128 := verified_hot (by decide +kernel)
private theorem interval1034304 : Range fixed 1034304 128 := verified_hot (by decide +kernel)
private theorem interval1034432 : Range fixed 1034432 128 := verified_hot (by decide +kernel)

theorem page1007 : Range fixed 1033536 1024 :=
  (((interval1033536.append interval1033664).append (interval1033792.append interval1033920)).append ((interval1034048.append interval1034176).append (interval1034304.append interval1034432)))

end Sic4.Anchor.Replay.GraphTrace
