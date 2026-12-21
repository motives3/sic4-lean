import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 202049 through 203072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval202048 : Range fixed 202048 128 := verified_hot (by decide +kernel)
private theorem interval202176 : Range fixed 202176 128 := verified_hot (by decide +kernel)
private theorem interval202304 : Range fixed 202304 128 := verified_hot (by decide +kernel)
private theorem interval202432 : Range fixed 202432 128 := verified_hot (by decide +kernel)
private theorem interval202560 : Range fixed 202560 128 := verified_hot (by decide +kernel)
private theorem interval202688 : Range fixed 202688 128 := verified_hot (by decide +kernel)
private theorem interval202816 : Range fixed 202816 128 := verified_hot (by decide +kernel)
private theorem interval202944 : Range fixed 202944 128 := verified_hot (by decide +kernel)

theorem page195 : Range fixed 202048 1024 :=
  (((interval202048.append interval202176).append (interval202304.append interval202432)).append ((interval202560.append interval202688).append (interval202816.append interval202944)))

end Sic4.Anchor.Replay.GraphTrace
