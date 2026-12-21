import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 156993 through 158016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval156992 : Range fixed 156992 128 := verified_hot (by decide +kernel)
private theorem interval157120 : Range fixed 157120 128 := verified_hot (by decide +kernel)
private theorem interval157248 : Range fixed 157248 128 := verified_hot (by decide +kernel)
private theorem interval157376 : Range fixed 157376 128 := verified_hot (by decide +kernel)
private theorem interval157504 : Range fixed 157504 128 := verified_hot (by decide +kernel)
private theorem interval157632 : Range fixed 157632 128 := verified_hot (by decide +kernel)
private theorem interval157760 : Range fixed 157760 128 := verified_hot (by decide +kernel)
private theorem interval157888 : Range fixed 157888 128 := verified_hot (by decide +kernel)

theorem page151 : Range fixed 156992 1024 :=
  (((interval156992.append interval157120).append (interval157248.append interval157376)).append ((interval157504.append interval157632).append (interval157760.append interval157888)))

end Sic4.Anchor.Replay.GraphTrace
