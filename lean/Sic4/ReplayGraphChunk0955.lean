import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 980289 through 981312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval980288 : Range fixed 980288 128 := verified_hot (by decide +kernel)
private theorem interval980416 : Range fixed 980416 128 := verified_hot (by decide +kernel)
private theorem interval980544 : Range fixed 980544 128 := verified_hot (by decide +kernel)
private theorem interval980672 : Range fixed 980672 128 := verified_hot (by decide +kernel)
private theorem interval980800 : Range fixed 980800 128 := verified_hot (by decide +kernel)
private theorem interval980928 : Range fixed 980928 128 := verified_hot (by decide +kernel)
private theorem interval981056 : Range fixed 981056 128 := verified_hot (by decide +kernel)
private theorem interval981184 : Range fixed 981184 128 := verified_hot (by decide +kernel)

theorem page955 : Range fixed 980288 1024 :=
  (((interval980288.append interval980416).append (interval980544.append interval980672)).append ((interval980800.append interval980928).append (interval981056.append interval981184)))

end Sic4.Anchor.Replay.GraphTrace
