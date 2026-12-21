import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 670017 through 671040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval670016 : Range fixed 670016 128 := verified_hot (by decide +kernel)
private theorem interval670144 : Range fixed 670144 128 := verified_hot (by decide +kernel)
private theorem interval670272 : Range fixed 670272 128 := verified_hot (by decide +kernel)
private theorem interval670400 : Range fixed 670400 128 := verified_hot (by decide +kernel)
private theorem interval670528 : Range fixed 670528 128 := verified_hot (by decide +kernel)
private theorem interval670656 : Range fixed 670656 128 := verified_hot (by decide +kernel)
private theorem interval670784 : Range fixed 670784 128 := verified_hot (by decide +kernel)
private theorem interval670912 : Range fixed 670912 128 := verified_hot (by decide +kernel)

theorem page652 : Range fixed 670016 1024 :=
  (((interval670016.append interval670144).append (interval670272.append interval670400)).append ((interval670528.append interval670656).append (interval670784.append interval670912)))

end Sic4.Anchor.Replay.GraphTrace
