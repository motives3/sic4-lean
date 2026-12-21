import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 191809 through 192832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval191808 : Range fixed 191808 128 := verified_hot (by decide +kernel)
private theorem interval191936 : Range fixed 191936 128 := verified_hot (by decide +kernel)
private theorem interval192064 : Range fixed 192064 128 := verified_hot (by decide +kernel)
private theorem interval192192 : Range fixed 192192 128 := verified_hot (by decide +kernel)
private theorem interval192320 : Range fixed 192320 128 := verified_hot (by decide +kernel)
private theorem interval192448 : Range fixed 192448 128 := verified_hot (by decide +kernel)
private theorem interval192576 : Range fixed 192576 128 := verified_hot (by decide +kernel)
private theorem interval192704 : Range fixed 192704 128 := verified_hot (by decide +kernel)

theorem page185 : Range fixed 191808 1024 :=
  (((interval191808.append interval191936).append (interval192064.append interval192192)).append ((interval192320.append interval192448).append (interval192576.append interval192704)))

end Sic4.Anchor.Replay.GraphTrace
