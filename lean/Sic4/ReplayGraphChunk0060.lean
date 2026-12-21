import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 63809 through 64832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval63808 : Range fixed 63808 128 := verified_hot (by decide +kernel)
private theorem interval63936 : Range fixed 63936 128 := verified_hot (by decide +kernel)
private theorem interval64064 : Range fixed 64064 128 := verified_hot (by decide +kernel)
private theorem interval64192 : Range fixed 64192 128 := verified_hot (by decide +kernel)
private theorem interval64320 : Range fixed 64320 128 := verified_hot (by decide +kernel)
private theorem interval64448 : Range fixed 64448 128 := verified_hot (by decide +kernel)
private theorem interval64576 : Range fixed 64576 128 := verified_hot (by decide +kernel)
private theorem interval64704 : Range fixed 64704 128 := verified_hot (by decide +kernel)

theorem page60 : Range fixed 63808 1024 :=
  (((interval63808.append interval63936).append (interval64064.append interval64192)).append ((interval64320.append interval64448).append (interval64576.append interval64704)))

end Sic4.Anchor.Replay.GraphTrace
