import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 642369 through 643392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval642368 : Range fixed 642368 128 := verified_hot (by decide +kernel)
private theorem interval642496 : Range fixed 642496 128 := verified_hot (by decide +kernel)
private theorem interval642624 : Range fixed 642624 128 := verified_hot (by decide +kernel)
private theorem interval642752 : Range fixed 642752 128 := verified_hot (by decide +kernel)
private theorem interval642880 : Range fixed 642880 128 := verified_hot (by decide +kernel)
private theorem interval643008 : Range fixed 643008 128 := verified_hot (by decide +kernel)
private theorem interval643136 : Range fixed 643136 128 := verified_hot (by decide +kernel)
private theorem interval643264 : Range fixed 643264 128 := verified_hot (by decide +kernel)

theorem page625 : Range fixed 642368 1024 :=
  (((interval642368.append interval642496).append (interval642624.append interval642752)).append ((interval642880.append interval643008).append (interval643136.append interval643264)))

end Sic4.Anchor.Replay.GraphTrace
