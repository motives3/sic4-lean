import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 298305 through 299328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval298304 : Range fixed 298304 128 := verified_hot (by decide +kernel)
private theorem interval298432 : Range fixed 298432 128 := verified_hot (by decide +kernel)
private theorem interval298560 : Range fixed 298560 128 := verified_hot (by decide +kernel)
private theorem interval298688 : Range fixed 298688 128 := verified_hot (by decide +kernel)
private theorem interval298816 : Range fixed 298816 128 := verified_hot (by decide +kernel)
private theorem interval298944 : Range fixed 298944 128 := verified_hot (by decide +kernel)
private theorem interval299072 : Range fixed 299072 128 := verified_hot (by decide +kernel)
private theorem interval299200 : Range fixed 299200 128 := verified_hot (by decide +kernel)

theorem page289 : Range fixed 298304 1024 :=
  (((interval298304.append interval298432).append (interval298560.append interval298688)).append ((interval298816.append interval298944).append (interval299072.append interval299200)))

end Sic4.Anchor.Replay.GraphTrace
