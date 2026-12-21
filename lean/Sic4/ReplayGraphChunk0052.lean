import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 55617 through 56640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval55616 : Range fixed 55616 128 := verified_hot (by decide +kernel)
private theorem interval55744 : Range fixed 55744 128 := verified_hot (by decide +kernel)
private theorem interval55872 : Range fixed 55872 128 := verified_hot (by decide +kernel)
private theorem interval56000 : Range fixed 56000 128 := verified_hot (by decide +kernel)
private theorem interval56128 : Range fixed 56128 128 := verified_hot (by decide +kernel)
private theorem interval56256 : Range fixed 56256 128 := verified_hot (by decide +kernel)
private theorem interval56384 : Range fixed 56384 128 := verified_hot (by decide +kernel)
private theorem interval56512 : Range fixed 56512 128 := verified_hot (by decide +kernel)

theorem page52 : Range fixed 55616 1024 :=
  (((interval55616.append interval55744).append (interval55872.append interval56000)).append ((interval56128.append interval56256).append (interval56384.append interval56512)))

end Sic4.Anchor.Replay.GraphTrace
