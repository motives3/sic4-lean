import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 824641 through 825664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval824640 : Range fixed 824640 128 := verified_hot (by decide +kernel)
private theorem interval824768 : Range fixed 824768 128 := verified_hot (by decide +kernel)
private theorem interval824896 : Range fixed 824896 128 := verified_hot (by decide +kernel)
private theorem interval825024 : Range fixed 825024 128 := verified_hot (by decide +kernel)
private theorem interval825152 : Range fixed 825152 128 := verified_hot (by decide +kernel)
private theorem interval825280 : Range fixed 825280 128 := verified_hot (by decide +kernel)
private theorem interval825408 : Range fixed 825408 128 := verified_hot (by decide +kernel)
private theorem interval825536 : Range fixed 825536 128 := verified_hot (by decide +kernel)

theorem page803 : Range fixed 824640 1024 :=
  (((interval824640.append interval824768).append (interval824896.append interval825024)).append ((interval825152.append interval825280).append (interval825408.append interval825536)))

end Sic4.Anchor.Replay.GraphTrace
