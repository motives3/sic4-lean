import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 671041 through 672064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval671040 : Range fixed 671040 128 := verified_hot (by decide +kernel)
private theorem interval671168 : Range fixed 671168 128 := verified_hot (by decide +kernel)
private theorem interval671296 : Range fixed 671296 128 := verified_hot (by decide +kernel)
private theorem interval671424 : Range fixed 671424 128 := verified_hot (by decide +kernel)
private theorem interval671552 : Range fixed 671552 128 := verified_hot (by decide +kernel)
private theorem interval671680 : Range fixed 671680 128 := verified_hot (by decide +kernel)
private theorem interval671808 : Range fixed 671808 128 := verified_hot (by decide +kernel)
private theorem interval671936 : Range fixed 671936 128 := verified_hot (by decide +kernel)

theorem page653 : Range fixed 671040 1024 :=
  (((interval671040.append interval671168).append (interval671296.append interval671424)).append ((interval671552.append interval671680).append (interval671808.append interval671936)))

end Sic4.Anchor.Replay.GraphTrace
