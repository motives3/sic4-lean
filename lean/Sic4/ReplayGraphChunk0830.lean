import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 852289 through 853312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval852288 : Range fixed 852288 128 := verified_hot (by decide +kernel)
private theorem interval852416 : Range fixed 852416 128 := verified_hot (by decide +kernel)
private theorem interval852544 : Range fixed 852544 128 := verified_hot (by decide +kernel)
private theorem interval852672 : Range fixed 852672 128 := verified_hot (by decide +kernel)
private theorem interval852800 : Range fixed 852800 128 := verified_hot (by decide +kernel)
private theorem interval852928 : Range fixed 852928 128 := verified_hot (by decide +kernel)
private theorem interval853056 : Range fixed 853056 128 := verified_hot (by decide +kernel)
private theorem interval853184 : Range fixed 853184 128 := verified_hot (by decide +kernel)

theorem page830 : Range fixed 852288 1024 :=
  (((interval852288.append interval852416).append (interval852544.append interval852672)).append ((interval852800.append interval852928).append (interval853056.append interval853184)))

end Sic4.Anchor.Replay.GraphTrace
