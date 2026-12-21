import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1003841 through 1004864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1003840 : Range fixed 1003840 128 := verified_hot (by decide +kernel)
private theorem interval1003968 : Range fixed 1003968 128 := verified_hot (by decide +kernel)
private theorem interval1004096 : Range fixed 1004096 128 := verified_hot (by decide +kernel)
private theorem interval1004224 : Range fixed 1004224 128 := verified_hot (by decide +kernel)
private theorem interval1004352 : Range fixed 1004352 128 := verified_hot (by decide +kernel)
private theorem interval1004480 : Range fixed 1004480 128 := verified_hot (by decide +kernel)
private theorem interval1004608 : Range fixed 1004608 128 := verified_hot (by decide +kernel)
private theorem interval1004736 : Range fixed 1004736 128 := verified_hot (by decide +kernel)

theorem page978 : Range fixed 1003840 1024 :=
  (((interval1003840.append interval1003968).append (interval1004096.append interval1004224)).append ((interval1004352.append interval1004480).append (interval1004608.append interval1004736)))

end Sic4.Anchor.Replay.GraphTrace
