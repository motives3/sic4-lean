import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 799041 through 800064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval799040 : Range fixed 799040 128 := verified_hot (by decide +kernel)
private theorem interval799168 : Range fixed 799168 128 := verified_hot (by decide +kernel)
private theorem interval799296 : Range fixed 799296 128 := verified_hot (by decide +kernel)
private theorem interval799424 : Range fixed 799424 128 := verified_hot (by decide +kernel)
private theorem interval799552 : Range fixed 799552 128 := verified_hot (by decide +kernel)
private theorem interval799680 : Range fixed 799680 128 := verified_hot (by decide +kernel)
private theorem interval799808 : Range fixed 799808 128 := verified_hot (by decide +kernel)
private theorem interval799936 : Range fixed 799936 128 := verified_hot (by decide +kernel)

theorem page778 : Range fixed 799040 1024 :=
  (((interval799040.append interval799168).append (interval799296.append interval799424)).append ((interval799552.append interval799680).append (interval799808.append interval799936)))

end Sic4.Anchor.Replay.GraphTrace
