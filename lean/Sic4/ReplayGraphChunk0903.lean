import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 927041 through 928064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval927040 : Range fixed 927040 128 := verified_hot (by decide +kernel)
private theorem interval927168 : Range fixed 927168 128 := verified_hot (by decide +kernel)
private theorem interval927296 : Range fixed 927296 128 := verified_hot (by decide +kernel)
private theorem interval927424 : Range fixed 927424 128 := verified_hot (by decide +kernel)
private theorem interval927552 : Range fixed 927552 128 := verified_hot (by decide +kernel)
private theorem interval927680 : Range fixed 927680 128 := verified_hot (by decide +kernel)
private theorem interval927808 : Range fixed 927808 128 := verified_hot (by decide +kernel)
private theorem interval927936 : Range fixed 927936 128 := verified_hot (by decide +kernel)

theorem page903 : Range fixed 927040 1024 :=
  (((interval927040.append interval927168).append (interval927296.append interval927424)).append ((interval927552.append interval927680).append (interval927808.append interval927936)))

end Sic4.Anchor.Replay.GraphTrace
