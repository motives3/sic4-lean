import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 170305 through 171328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval170304 : Range fixed 170304 128 := verified_hot (by decide +kernel)
private theorem interval170432 : Range fixed 170432 128 := verified_hot (by decide +kernel)
private theorem interval170560 : Range fixed 170560 128 := verified_hot (by decide +kernel)
private theorem interval170688 : Range fixed 170688 128 := verified_hot (by decide +kernel)
private theorem interval170816 : Range fixed 170816 128 := verified_hot (by decide +kernel)
private theorem interval170944 : Range fixed 170944 128 := verified_hot (by decide +kernel)
private theorem interval171072 : Range fixed 171072 128 := verified_hot (by decide +kernel)
private theorem interval171200 : Range fixed 171200 128 := verified_hot (by decide +kernel)

theorem page164 : Range fixed 170304 1024 :=
  (((interval170304.append interval170432).append (interval170560.append interval170688)).append ((interval170816.append interval170944).append (interval171072.append interval171200)))

end Sic4.Anchor.Replay.GraphTrace
