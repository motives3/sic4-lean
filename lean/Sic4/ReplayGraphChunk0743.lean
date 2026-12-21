import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 763201 through 764224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval763200 : Range fixed 763200 128 := verified_hot (by decide +kernel)
private theorem interval763328 : Range fixed 763328 128 := verified_hot (by decide +kernel)
private theorem interval763456 : Range fixed 763456 128 := verified_hot (by decide +kernel)
private theorem interval763584 : Range fixed 763584 128 := verified_hot (by decide +kernel)
private theorem interval763712 : Range fixed 763712 128 := verified_hot (by decide +kernel)
private theorem interval763840 : Range fixed 763840 128 := verified_hot (by decide +kernel)
private theorem interval763968 : Range fixed 763968 128 := verified_hot (by decide +kernel)
private theorem interval764096 : Range fixed 764096 128 := verified_hot (by decide +kernel)

theorem page743 : Range fixed 763200 1024 :=
  (((interval763200.append interval763328).append (interval763456.append interval763584)).append ((interval763712.append interval763840).append (interval763968.append interval764096)))

end Sic4.Anchor.Replay.GraphTrace
