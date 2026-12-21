import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 761153 through 762176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval761152 : Range fixed 761152 128 := verified_hot (by decide +kernel)
private theorem interval761280 : Range fixed 761280 128 := verified_hot (by decide +kernel)
private theorem interval761408 : Range fixed 761408 128 := verified_hot (by decide +kernel)
private theorem interval761536 : Range fixed 761536 128 := verified_hot (by decide +kernel)
private theorem interval761664 : Range fixed 761664 128 := verified_hot (by decide +kernel)
private theorem interval761792 : Range fixed 761792 128 := verified_hot (by decide +kernel)
private theorem interval761920 : Range fixed 761920 128 := verified_hot (by decide +kernel)
private theorem interval762048 : Range fixed 762048 128 := verified_hot (by decide +kernel)

theorem page741 : Range fixed 761152 1024 :=
  (((interval761152.append interval761280).append (interval761408.append interval761536)).append ((interval761664.append interval761792).append (interval761920.append interval762048)))

end Sic4.Anchor.Replay.GraphTrace
