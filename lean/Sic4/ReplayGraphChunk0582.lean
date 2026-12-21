import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 598337 through 599360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval598336 : Range fixed 598336 128 := verified_hot (by decide +kernel)
private theorem interval598464 : Range fixed 598464 128 := verified_hot (by decide +kernel)
private theorem interval598592 : Range fixed 598592 128 := verified_hot (by decide +kernel)
private theorem interval598720 : Range fixed 598720 128 := verified_hot (by decide +kernel)
private theorem interval598848 : Range fixed 598848 128 := verified_hot (by decide +kernel)
private theorem interval598976 : Range fixed 598976 128 := verified_hot (by decide +kernel)
private theorem interval599104 : Range fixed 599104 128 := verified_hot (by decide +kernel)
private theorem interval599232 : Range fixed 599232 128 := verified_hot (by decide +kernel)

theorem page582 : Range fixed 598336 1024 :=
  (((interval598336.append interval598464).append (interval598592.append interval598720)).append ((interval598848.append interval598976).append (interval599104.append interval599232)))

end Sic4.Anchor.Replay.GraphTrace
