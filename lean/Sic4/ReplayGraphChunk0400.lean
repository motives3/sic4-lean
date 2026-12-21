import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 411969 through 412992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval411968 : Range fixed 411968 128 := verified_hot (by decide +kernel)
private theorem interval412096 : Range fixed 412096 128 := verified_hot (by decide +kernel)
private theorem interval412224 : Range fixed 412224 128 := verified_hot (by decide +kernel)
private theorem interval412352 : Range fixed 412352 128 := verified_hot (by decide +kernel)
private theorem interval412480 : Range fixed 412480 128 := verified_hot (by decide +kernel)
private theorem interval412608 : Range fixed 412608 128 := verified_hot (by decide +kernel)
private theorem interval412736 : Range fixed 412736 128 := verified_hot (by decide +kernel)
private theorem interval412864 : Range fixed 412864 128 := verified_hot (by decide +kernel)

theorem page400 : Range fixed 411968 1024 :=
  (((interval411968.append interval412096).append (interval412224.append interval412352)).append ((interval412480.append interval412608).append (interval412736.append interval412864)))

end Sic4.Anchor.Replay.GraphTrace
