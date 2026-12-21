import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 668993 through 670016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval668992 : Range fixed 668992 128 := verified_hot (by decide +kernel)
private theorem interval669120 : Range fixed 669120 128 := verified_hot (by decide +kernel)
private theorem interval669248 : Range fixed 669248 128 := verified_hot (by decide +kernel)
private theorem interval669376 : Range fixed 669376 128 := verified_hot (by decide +kernel)
private theorem interval669504 : Range fixed 669504 128 := verified_hot (by decide +kernel)
private theorem interval669632 : Range fixed 669632 128 := verified_hot (by decide +kernel)
private theorem interval669760 : Range fixed 669760 128 := verified_hot (by decide +kernel)
private theorem interval669888 : Range fixed 669888 128 := verified_hot (by decide +kernel)

theorem page651 : Range fixed 668992 1024 :=
  (((interval668992.append interval669120).append (interval669248.append interval669376)).append ((interval669504.append interval669632).append (interval669760.append interval669888)))

end Sic4.Anchor.Replay.GraphTrace
