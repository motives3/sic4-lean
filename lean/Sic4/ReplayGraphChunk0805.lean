import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 826689 through 827712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval826688 : Range fixed 826688 128 := verified_hot (by decide +kernel)
private theorem interval826816 : Range fixed 826816 128 := verified_hot (by decide +kernel)
private theorem interval826944 : Range fixed 826944 128 := verified_hot (by decide +kernel)
private theorem interval827072 : Range fixed 827072 128 := verified_hot (by decide +kernel)
private theorem interval827200 : Range fixed 827200 128 := verified_hot (by decide +kernel)
private theorem interval827328 : Range fixed 827328 128 := verified_hot (by decide +kernel)
private theorem interval827456 : Range fixed 827456 128 := verified_hot (by decide +kernel)
private theorem interval827584 : Range fixed 827584 128 := verified_hot (by decide +kernel)

theorem page805 : Range fixed 826688 1024 :=
  (((interval826688.append interval826816).append (interval826944.append interval827072)).append ((interval827200.append interval827328).append (interval827456.append interval827584)))

end Sic4.Anchor.Replay.GraphTrace
