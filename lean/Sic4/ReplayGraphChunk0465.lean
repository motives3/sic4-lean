import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 478529 through 479552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval478528 : Range fixed 478528 128 := verified_hot (by decide +kernel)
private theorem interval478656 : Range fixed 478656 128 := verified_hot (by decide +kernel)
private theorem interval478784 : Range fixed 478784 128 := verified_hot (by decide +kernel)
private theorem interval478912 : Range fixed 478912 128 := verified_hot (by decide +kernel)
private theorem interval479040 : Range fixed 479040 128 := verified_hot (by decide +kernel)
private theorem interval479168 : Range fixed 479168 128 := verified_hot (by decide +kernel)
private theorem interval479296 : Range fixed 479296 128 := verified_hot (by decide +kernel)
private theorem interval479424 : Range fixed 479424 128 := verified_hot (by decide +kernel)

theorem page465 : Range fixed 478528 1024 :=
  (((interval478528.append interval478656).append (interval478784.append interval478912)).append ((interval479040.append interval479168).append (interval479296.append interval479424)))

end Sic4.Anchor.Replay.GraphTrace
