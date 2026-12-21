import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 575809 through 576832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval575808 : Range fixed 575808 128 := verified_hot (by decide +kernel)
private theorem interval575936 : Range fixed 575936 128 := verified_hot (by decide +kernel)
private theorem interval576064 : Range fixed 576064 128 := verified_hot (by decide +kernel)
private theorem interval576192 : Range fixed 576192 128 := verified_hot (by decide +kernel)
private theorem interval576320 : Range fixed 576320 128 := verified_hot (by decide +kernel)
private theorem interval576448 : Range fixed 576448 128 := verified_hot (by decide +kernel)
private theorem interval576576 : Range fixed 576576 128 := verified_hot (by decide +kernel)
private theorem interval576704 : Range fixed 576704 128 := verified_hot (by decide +kernel)

theorem page560 : Range fixed 575808 1024 :=
  (((interval575808.append interval575936).append (interval576064.append interval576192)).append ((interval576320.append interval576448).append (interval576576.append interval576704)))

end Sic4.Anchor.Replay.GraphTrace
