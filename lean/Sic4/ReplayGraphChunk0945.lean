import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 970049 through 971072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval970048 : Range fixed 970048 128 := verified_hot (by decide +kernel)
private theorem interval970176 : Range fixed 970176 128 := verified_hot (by decide +kernel)
private theorem interval970304 : Range fixed 970304 128 := verified_hot (by decide +kernel)
private theorem interval970432 : Range fixed 970432 128 := verified_hot (by decide +kernel)
private theorem interval970560 : Range fixed 970560 128 := verified_hot (by decide +kernel)
private theorem interval970688 : Range fixed 970688 128 := verified_hot (by decide +kernel)
private theorem interval970816 : Range fixed 970816 128 := verified_hot (by decide +kernel)
private theorem interval970944 : Range fixed 970944 128 := verified_hot (by decide +kernel)

theorem page945 : Range fixed 970048 1024 :=
  (((interval970048.append interval970176).append (interval970304.append interval970432)).append ((interval970560.append interval970688).append (interval970816.append interval970944)))

end Sic4.Anchor.Replay.GraphTrace
