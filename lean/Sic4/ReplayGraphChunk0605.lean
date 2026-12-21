import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 621889 through 622912. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval621888 : Range fixed 621888 128 := verified_hot (by decide +kernel)
private theorem interval622016 : Range fixed 622016 128 := verified_hot (by decide +kernel)
private theorem interval622144 : Range fixed 622144 128 := verified_hot (by decide +kernel)
private theorem interval622272 : Range fixed 622272 128 := verified_hot (by decide +kernel)
private theorem interval622400 : Range fixed 622400 128 := verified_hot (by decide +kernel)
private theorem interval622528 : Range fixed 622528 128 := verified_hot (by decide +kernel)
private theorem interval622656 : Range fixed 622656 128 := verified_hot (by decide +kernel)
private theorem interval622784 : Range fixed 622784 128 := verified_hot (by decide +kernel)

theorem page605 : Range fixed 621888 1024 :=
  (((interval621888.append interval622016).append (interval622144.append interval622272)).append ((interval622400.append interval622528).append (interval622656.append interval622784)))

end Sic4.Anchor.Replay.GraphTrace
