import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 108865 through 109888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval108864 : Range fixed 108864 128 := verified_hot (by decide +kernel)
private theorem interval108992 : Range fixed 108992 128 := verified_hot (by decide +kernel)
private theorem interval109120 : Range fixed 109120 128 := verified_hot (by decide +kernel)
private theorem interval109248 : Range fixed 109248 128 := verified_hot (by decide +kernel)
private theorem interval109376 : Range fixed 109376 128 := verified_hot (by decide +kernel)
private theorem interval109504 : Range fixed 109504 128 := verified_hot (by decide +kernel)
private theorem interval109632 : Range fixed 109632 128 := verified_hot (by decide +kernel)
private theorem interval109760 : Range fixed 109760 128 := verified_hot (by decide +kernel)

theorem page104 : Range fixed 108864 1024 :=
  (((interval108864.append interval108992).append (interval109120.append interval109248)).append ((interval109376.append interval109504).append (interval109632.append interval109760)))

end Sic4.Anchor.Replay.GraphTrace
