import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1025345 through 1026368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1025344 : Range fixed 1025344 128 := verified_hot (by decide +kernel)
private theorem interval1025472 : Range fixed 1025472 128 := verified_hot (by decide +kernel)
private theorem interval1025600 : Range fixed 1025600 128 := verified_hot (by decide +kernel)
private theorem interval1025728 : Range fixed 1025728 128 := verified_hot (by decide +kernel)
private theorem interval1025856 : Range fixed 1025856 128 := verified_hot (by decide +kernel)
private theorem interval1025984 : Range fixed 1025984 128 := verified_hot (by decide +kernel)
private theorem interval1026112 : Range fixed 1026112 128 := verified_hot (by decide +kernel)
private theorem interval1026240 : Range fixed 1026240 128 := verified_hot (by decide +kernel)

theorem page999 : Range fixed 1025344 1024 :=
  (((interval1025344.append interval1025472).append (interval1025600.append interval1025728)).append ((interval1025856.append interval1025984).append (interval1026112.append interval1026240)))

end Sic4.Anchor.Replay.GraphTrace
