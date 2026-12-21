import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 891201 through 892224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval891200 : Range fixed 891200 128 := verified_hot (by decide +kernel)
private theorem interval891328 : Range fixed 891328 128 := verified_hot (by decide +kernel)
private theorem interval891456 : Range fixed 891456 128 := verified_hot (by decide +kernel)
private theorem interval891584 : Range fixed 891584 128 := verified_hot (by decide +kernel)
private theorem interval891712 : Range fixed 891712 128 := verified_hot (by decide +kernel)
private theorem interval891840 : Range fixed 891840 128 := verified_hot (by decide +kernel)
private theorem interval891968 : Range fixed 891968 128 := verified_hot (by decide +kernel)
private theorem interval892096 : Range fixed 892096 128 := verified_hot (by decide +kernel)

theorem page868 : Range fixed 891200 1024 :=
  (((interval891200.append interval891328).append (interval891456.append interval891584)).append ((interval891712.append interval891840).append (interval891968.append interval892096)))

end Sic4.Anchor.Replay.GraphTrace
