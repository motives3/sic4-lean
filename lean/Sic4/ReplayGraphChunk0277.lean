import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 286017 through 287040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval286016 : Range fixed 286016 128 := verified_hot (by decide +kernel)
private theorem interval286144 : Range fixed 286144 128 := verified_hot (by decide +kernel)
private theorem interval286272 : Range fixed 286272 128 := verified_hot (by decide +kernel)
private theorem interval286400 : Range fixed 286400 128 := verified_hot (by decide +kernel)
private theorem interval286528 : Range fixed 286528 128 := verified_hot (by decide +kernel)
private theorem interval286656 : Range fixed 286656 128 := verified_hot (by decide +kernel)
private theorem interval286784 : Range fixed 286784 128 := verified_hot (by decide +kernel)
private theorem interval286912 : Range fixed 286912 128 := verified_hot (by decide +kernel)

theorem page277 : Range fixed 286016 1024 :=
  (((interval286016.append interval286144).append (interval286272.append interval286400)).append ((interval286528.append interval286656).append (interval286784.append interval286912)))

end Sic4.Anchor.Replay.GraphTrace
