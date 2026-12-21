import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 249153 through 250176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval249152 : Range fixed 249152 128 := verified_hot (by decide +kernel)
private theorem interval249280 : Range fixed 249280 128 := verified_hot (by decide +kernel)
private theorem interval249408 : Range fixed 249408 128 := verified_hot (by decide +kernel)
private theorem interval249536 : Range fixed 249536 128 := verified_hot (by decide +kernel)
private theorem interval249664 : Range fixed 249664 128 := verified_hot (by decide +kernel)
private theorem interval249792 : Range fixed 249792 128 := verified_hot (by decide +kernel)
private theorem interval249920 : Range fixed 249920 128 := verified_hot (by decide +kernel)
private theorem interval250048 : Range fixed 250048 128 := verified_hot (by decide +kernel)

theorem page241 : Range fixed 249152 1024 :=
  (((interval249152.append interval249280).append (interval249408.append interval249536)).append ((interval249664.append interval249792).append (interval249920.append interval250048)))

end Sic4.Anchor.Replay.GraphTrace
