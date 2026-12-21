import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 476481 through 477504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval476480 : Range fixed 476480 128 := verified_hot (by decide +kernel)
private theorem interval476608 : Range fixed 476608 128 := verified_hot (by decide +kernel)
private theorem interval476736 : Range fixed 476736 128 := verified_hot (by decide +kernel)
private theorem interval476864 : Range fixed 476864 128 := verified_hot (by decide +kernel)
private theorem interval476992 : Range fixed 476992 128 := verified_hot (by decide +kernel)
private theorem interval477120 : Range fixed 477120 128 := verified_hot (by decide +kernel)
private theorem interval477248 : Range fixed 477248 128 := verified_hot (by decide +kernel)
private theorem interval477376 : Range fixed 477376 128 := verified_hot (by decide +kernel)

theorem page463 : Range fixed 476480 1024 :=
  (((interval476480.append interval476608).append (interval476736.append interval476864)).append ((interval476992.append interval477120).append (interval477248.append interval477376)))

end Sic4.Anchor.Replay.GraphTrace
