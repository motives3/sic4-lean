import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 3393 through 4416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval3392 : Range fixed 3392 128 := verified_hot (by decide +kernel)
private theorem interval3520 : Range fixed 3520 128 := verified_hot (by decide +kernel)
private theorem interval3648 : Range fixed 3648 128 := verified_hot (by decide +kernel)
private theorem interval3776 : Range fixed 3776 128 := verified_hot (by decide +kernel)
private theorem interval3904 : Range fixed 3904 128 := verified_hot (by decide +kernel)
private theorem interval4032 : Range fixed 4032 128 := verified_hot (by decide +kernel)
private theorem interval4160 : Range fixed 4160 128 := verified_hot (by decide +kernel)
private theorem interval4288 : Range fixed 4288 128 := verified_hot (by decide +kernel)

theorem page1 : Range fixed 3392 1024 :=
  (((interval3392.append interval3520).append (interval3648.append interval3776)).append ((interval3904.append interval4032).append (interval4160.append interval4288)))

end Sic4.Anchor.Replay.GraphTrace
