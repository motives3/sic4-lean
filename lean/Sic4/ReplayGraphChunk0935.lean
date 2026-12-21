import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 959809 through 960832. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval959808 : Range fixed 959808 128 := verified_hot (by decide +kernel)
private theorem interval959936 : Range fixed 959936 128 := verified_hot (by decide +kernel)
private theorem interval960064 : Range fixed 960064 128 := verified_hot (by decide +kernel)
private theorem interval960192 : Range fixed 960192 128 := verified_hot (by decide +kernel)
private theorem interval960320 : Range fixed 960320 128 := verified_hot (by decide +kernel)
private theorem interval960448 : Range fixed 960448 128 := verified_hot (by decide +kernel)
private theorem interval960576 : Range fixed 960576 128 := verified_hot (by decide +kernel)
private theorem interval960704 : Range fixed 960704 128 := verified_hot (by decide +kernel)

theorem page935 : Range fixed 959808 1024 :=
  (((interval959808.append interval959936).append (interval960064.append interval960192)).append ((interval960320.append interval960448).append (interval960576.append interval960704)))

end Sic4.Anchor.Replay.GraphTrace
