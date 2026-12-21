import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1055041 through 1056064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1055040 : Range fixed 1055040 128 := verified_hot (by decide +kernel)
private theorem interval1055168 : Range fixed 1055168 128 := verified_hot (by decide +kernel)
private theorem interval1055296 : Range fixed 1055296 128 := verified_hot (by decide +kernel)
private theorem interval1055424 : Range fixed 1055424 128 := verified_hot (by decide +kernel)
private theorem interval1055552 : Range fixed 1055552 128 := verified_hot (by decide +kernel)
private theorem interval1055680 : Range fixed 1055680 128 := verified_hot (by decide +kernel)
private theorem interval1055808 : Range fixed 1055808 128 := verified_hot (by decide +kernel)
private theorem interval1055936 : Range fixed 1055936 128 := verified_hot (by decide +kernel)

theorem page1028 : Range fixed 1055040 1024 :=
  (((interval1055040.append interval1055168).append (interval1055296.append interval1055424)).append ((interval1055552.append interval1055680).append (interval1055808.append interval1055936)))

end Sic4.Anchor.Replay.GraphTrace
