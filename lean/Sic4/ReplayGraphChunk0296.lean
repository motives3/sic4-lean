import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 305473 through 306496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval305472 : Range fixed 305472 128 := verified_hot (by decide +kernel)
private theorem interval305600 : Range fixed 305600 128 := verified_hot (by decide +kernel)
private theorem interval305728 : Range fixed 305728 128 := verified_hot (by decide +kernel)
private theorem interval305856 : Range fixed 305856 128 := verified_hot (by decide +kernel)
private theorem interval305984 : Range fixed 305984 128 := verified_hot (by decide +kernel)
private theorem interval306112 : Range fixed 306112 128 := verified_hot (by decide +kernel)
private theorem interval306240 : Range fixed 306240 128 := verified_hot (by decide +kernel)
private theorem interval306368 : Range fixed 306368 128 := verified_hot (by decide +kernel)

theorem page296 : Range fixed 305472 1024 :=
  (((interval305472.append interval305600).append (interval305728.append interval305856)).append ((interval305984.append interval306112).append (interval306240.append interval306368)))

end Sic4.Anchor.Replay.GraphTrace
