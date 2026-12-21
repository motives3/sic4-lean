import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 380225 through 381248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval380224 : Range fixed 380224 128 := verified_hot (by decide +kernel)
private theorem interval380352 : Range fixed 380352 128 := verified_hot (by decide +kernel)
private theorem interval380480 : Range fixed 380480 128 := verified_hot (by decide +kernel)
private theorem interval380608 : Range fixed 380608 128 := verified_hot (by decide +kernel)
private theorem interval380736 : Range fixed 380736 128 := verified_hot (by decide +kernel)
private theorem interval380864 : Range fixed 380864 128 := verified_hot (by decide +kernel)
private theorem interval380992 : Range fixed 380992 128 := verified_hot (by decide +kernel)
private theorem interval381120 : Range fixed 381120 128 := verified_hot (by decide +kernel)

theorem page369 : Range fixed 380224 1024 :=
  (((interval380224.append interval380352).append (interval380480.append interval380608)).append ((interval380736.append interval380864).append (interval380992.append interval381120)))

end Sic4.Anchor.Replay.GraphTrace
