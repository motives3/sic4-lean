import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 435521 through 436544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval435520 : Range fixed 435520 128 := verified_hot (by decide +kernel)
private theorem interval435648 : Range fixed 435648 128 := verified_hot (by decide +kernel)
private theorem interval435776 : Range fixed 435776 128 := verified_hot (by decide +kernel)
private theorem interval435904 : Range fixed 435904 128 := verified_hot (by decide +kernel)
private theorem interval436032 : Range fixed 436032 128 := verified_hot (by decide +kernel)
private theorem interval436160 : Range fixed 436160 128 := verified_hot (by decide +kernel)
private theorem interval436288 : Range fixed 436288 128 := verified_hot (by decide +kernel)
private theorem interval436416 : Range fixed 436416 128 := verified_hot (by decide +kernel)

theorem page423 : Range fixed 435520 1024 :=
  (((interval435520.append interval435648).append (interval435776.append interval435904)).append ((interval436032.append interval436160).append (interval436288.append interval436416)))

end Sic4.Anchor.Replay.GraphTrace
