import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 27969 through 28992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval27968 : Range fixed 27968 128 := verified_hot (by decide +kernel)
private theorem interval28096 : Range fixed 28096 128 := verified_hot (by decide +kernel)
private theorem interval28224 : Range fixed 28224 128 := verified_hot (by decide +kernel)
private theorem interval28352 : Range fixed 28352 128 := verified_hot (by decide +kernel)
private theorem interval28480 : Range fixed 28480 128 := verified_hot (by decide +kernel)
private theorem interval28608 : Range fixed 28608 128 := verified_hot (by decide +kernel)
private theorem interval28736 : Range fixed 28736 128 := verified_hot (by decide +kernel)
private theorem interval28864 : Range fixed 28864 128 := verified_hot (by decide +kernel)

theorem page25 : Range fixed 27968 1024 :=
  (((interval27968.append interval28096).append (interval28224.append interval28352)).append ((interval28480.append interval28608).append (interval28736.append interval28864)))

end Sic4.Anchor.Replay.GraphTrace
