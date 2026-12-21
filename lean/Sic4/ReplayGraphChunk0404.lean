import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 416065 through 417088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval416064 : Range fixed 416064 128 := verified_hot (by decide +kernel)
private theorem interval416192 : Range fixed 416192 128 := verified_hot (by decide +kernel)
private theorem interval416320 : Range fixed 416320 128 := verified_hot (by decide +kernel)
private theorem interval416448 : Range fixed 416448 128 := verified_hot (by decide +kernel)
private theorem interval416576 : Range fixed 416576 128 := verified_hot (by decide +kernel)
private theorem interval416704 : Range fixed 416704 128 := verified_hot (by decide +kernel)
private theorem interval416832 : Range fixed 416832 128 := verified_hot (by decide +kernel)
private theorem interval416960 : Range fixed 416960 128 := verified_hot (by decide +kernel)

theorem page404 : Range fixed 416064 1024 :=
  (((interval416064.append interval416192).append (interval416320.append interval416448)).append ((interval416576.append interval416704).append (interval416832.append interval416960)))

end Sic4.Anchor.Replay.GraphTrace
