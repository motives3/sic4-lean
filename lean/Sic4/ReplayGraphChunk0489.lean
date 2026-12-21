import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 503105 through 504128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval503104 : Range fixed 503104 128 := verified_hot (by decide +kernel)
private theorem interval503232 : Range fixed 503232 128 := verified_hot (by decide +kernel)
private theorem interval503360 : Range fixed 503360 128 := verified_hot (by decide +kernel)
private theorem interval503488 : Range fixed 503488 128 := verified_hot (by decide +kernel)
private theorem interval503616 : Range fixed 503616 128 := verified_hot (by decide +kernel)
private theorem interval503744 : Range fixed 503744 128 := verified_hot (by decide +kernel)
private theorem interval503872 : Range fixed 503872 128 := verified_hot (by decide +kernel)
private theorem interval504000 : Range fixed 504000 128 := verified_hot (by decide +kernel)

theorem page489 : Range fixed 503104 1024 :=
  (((interval503104.append interval503232).append (interval503360.append interval503488)).append ((interval503616.append interval503744).append (interval503872.append interval504000)))

end Sic4.Anchor.Replay.GraphTrace
