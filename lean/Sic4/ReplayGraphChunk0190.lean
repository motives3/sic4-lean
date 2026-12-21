import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 196929 through 197952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval196928 : Range fixed 196928 128 := verified_hot (by decide +kernel)
private theorem interval197056 : Range fixed 197056 128 := verified_hot (by decide +kernel)
private theorem interval197184 : Range fixed 197184 128 := verified_hot (by decide +kernel)
private theorem interval197312 : Range fixed 197312 128 := verified_hot (by decide +kernel)
private theorem interval197440 : Range fixed 197440 128 := verified_hot (by decide +kernel)
private theorem interval197568 : Range fixed 197568 128 := verified_hot (by decide +kernel)
private theorem interval197696 : Range fixed 197696 128 := verified_hot (by decide +kernel)
private theorem interval197824 : Range fixed 197824 128 := verified_hot (by decide +kernel)

theorem page190 : Range fixed 196928 1024 :=
  (((interval196928.append interval197056).append (interval197184.append interval197312)).append ((interval197440.append interval197568).append (interval197696.append interval197824)))

end Sic4.Anchor.Replay.GraphTrace
