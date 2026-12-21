import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 43329 through 44352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval43328 : Range fixed 43328 128 := verified_hot (by decide +kernel)
private theorem interval43456 : Range fixed 43456 128 := verified_hot (by decide +kernel)
private theorem interval43584 : Range fixed 43584 128 := verified_hot (by decide +kernel)
private theorem interval43712 : Range fixed 43712 128 := verified_hot (by decide +kernel)
private theorem interval43840 : Range fixed 43840 128 := verified_hot (by decide +kernel)
private theorem interval43968 : Range fixed 43968 128 := verified_hot (by decide +kernel)
private theorem interval44096 : Range fixed 44096 128 := verified_hot (by decide +kernel)
private theorem interval44224 : Range fixed 44224 128 := verified_hot (by decide +kernel)

theorem page40 : Range fixed 43328 1024 :=
  (((interval43328.append interval43456).append (interval43584.append interval43712)).append ((interval43840.append interval43968).append (interval44096.append interval44224)))

end Sic4.Anchor.Replay.GraphTrace
