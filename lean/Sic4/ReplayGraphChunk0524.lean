import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 538945 through 539968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval538944 : Range fixed 538944 128 := verified_hot (by decide +kernel)
private theorem interval539072 : Range fixed 539072 128 := verified_hot (by decide +kernel)
private theorem interval539200 : Range fixed 539200 128 := verified_hot (by decide +kernel)
private theorem interval539328 : Range fixed 539328 128 := verified_hot (by decide +kernel)
private theorem interval539456 : Range fixed 539456 128 := verified_hot (by decide +kernel)
private theorem interval539584 : Range fixed 539584 128 := verified_hot (by decide +kernel)
private theorem interval539712 : Range fixed 539712 128 := verified_hot (by decide +kernel)
private theorem interval539840 : Range fixed 539840 128 := verified_hot (by decide +kernel)

theorem page524 : Range fixed 538944 1024 :=
  (((interval538944.append interval539072).append (interval539200.append interval539328)).append ((interval539456.append interval539584).append (interval539712.append interval539840)))

end Sic4.Anchor.Replay.GraphTrace
