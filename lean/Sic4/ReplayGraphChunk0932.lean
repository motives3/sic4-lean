import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 956737 through 957760. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval956736 : Range fixed 956736 128 := verified_hot (by decide +kernel)
private theorem interval956864 : Range fixed 956864 128 := verified_hot (by decide +kernel)
private theorem interval956992 : Range fixed 956992 128 := verified_hot (by decide +kernel)
private theorem interval957120 : Range fixed 957120 128 := verified_hot (by decide +kernel)
private theorem interval957248 : Range fixed 957248 128 := verified_hot (by decide +kernel)
private theorem interval957376 : Range fixed 957376 128 := verified_hot (by decide +kernel)
private theorem interval957504 : Range fixed 957504 128 := verified_hot (by decide +kernel)
private theorem interval957632 : Range fixed 957632 128 := verified_hot (by decide +kernel)

theorem page932 : Range fixed 956736 1024 :=
  (((interval956736.append interval956864).append (interval956992.append interval957120)).append ((interval957248.append interval957376).append (interval957504.append interval957632)))

end Sic4.Anchor.Replay.GraphTrace
