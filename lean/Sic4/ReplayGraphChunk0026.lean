import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 28993 through 30016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval28992 : Range fixed 28992 128 := verified_hot (by decide +kernel)
private theorem interval29120 : Range fixed 29120 128 := verified_hot (by decide +kernel)
private theorem interval29248 : Range fixed 29248 128 := verified_hot (by decide +kernel)
private theorem interval29376 : Range fixed 29376 128 := verified_hot (by decide +kernel)
private theorem interval29504 : Range fixed 29504 128 := verified_hot (by decide +kernel)
private theorem interval29632 : Range fixed 29632 128 := verified_hot (by decide +kernel)
private theorem interval29760 : Range fixed 29760 128 := verified_hot (by decide +kernel)
private theorem interval29888 : Range fixed 29888 128 := verified_hot (by decide +kernel)

theorem page26 : Range fixed 28992 1024 :=
  (((interval28992.append interval29120).append (interval29248.append interval29376)).append ((interval29504.append interval29632).append (interval29760.append interval29888)))

end Sic4.Anchor.Replay.GraphTrace
