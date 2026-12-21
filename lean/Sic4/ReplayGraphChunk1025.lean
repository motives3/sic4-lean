import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1051969 through 1052992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1051968 : Range fixed 1051968 128 := verified_hot (by decide +kernel)
private theorem interval1052096 : Range fixed 1052096 128 := verified_hot (by decide +kernel)
private theorem interval1052224 : Range fixed 1052224 128 := verified_hot (by decide +kernel)
private theorem interval1052352 : Range fixed 1052352 128 := verified_hot (by decide +kernel)
private theorem interval1052480 : Range fixed 1052480 128 := verified_hot (by decide +kernel)
private theorem interval1052608 : Range fixed 1052608 128 := verified_hot (by decide +kernel)
private theorem interval1052736 : Range fixed 1052736 128 := verified_hot (by decide +kernel)
private theorem interval1052864 : Range fixed 1052864 128 := verified_hot (by decide +kernel)

theorem page1025 : Range fixed 1051968 1024 :=
  (((interval1051968.append interval1052096).append (interval1052224.append interval1052352)).append ((interval1052480.append interval1052608).append (interval1052736.append interval1052864)))

end Sic4.Anchor.Replay.GraphTrace
