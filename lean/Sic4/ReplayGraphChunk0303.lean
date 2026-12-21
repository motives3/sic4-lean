import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 312641 through 313664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval312640 : Range fixed 312640 128 := verified_hot (by decide +kernel)
private theorem interval312768 : Range fixed 312768 128 := verified_hot (by decide +kernel)
private theorem interval312896 : Range fixed 312896 128 := verified_hot (by decide +kernel)
private theorem interval313024 : Range fixed 313024 128 := verified_hot (by decide +kernel)
private theorem interval313152 : Range fixed 313152 128 := verified_hot (by decide +kernel)
private theorem interval313280 : Range fixed 313280 128 := verified_hot (by decide +kernel)
private theorem interval313408 : Range fixed 313408 128 := verified_hot (by decide +kernel)
private theorem interval313536 : Range fixed 313536 128 := verified_hot (by decide +kernel)

theorem page303 : Range fixed 312640 1024 :=
  (((interval312640.append interval312768).append (interval312896.append interval313024)).append ((interval313152.append interval313280).append (interval313408.append interval313536)))

end Sic4.Anchor.Replay.GraphTrace
