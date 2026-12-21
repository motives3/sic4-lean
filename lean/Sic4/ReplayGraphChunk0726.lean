import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 745793 through 746816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval745792 : Range fixed 745792 128 := verified_hot (by decide +kernel)
private theorem interval745920 : Range fixed 745920 128 := verified_hot (by decide +kernel)
private theorem interval746048 : Range fixed 746048 128 := verified_hot (by decide +kernel)
private theorem interval746176 : Range fixed 746176 128 := verified_hot (by decide +kernel)
private theorem interval746304 : Range fixed 746304 128 := verified_hot (by decide +kernel)
private theorem interval746432 : Range fixed 746432 128 := verified_hot (by decide +kernel)
private theorem interval746560 : Range fixed 746560 128 := verified_hot (by decide +kernel)
private theorem interval746688 : Range fixed 746688 128 := verified_hot (by decide +kernel)

theorem page726 : Range fixed 745792 1024 :=
  (((interval745792.append interval745920).append (interval746048.append interval746176)).append ((interval746304.append interval746432).append (interval746560.append interval746688)))

end Sic4.Anchor.Replay.GraphTrace
