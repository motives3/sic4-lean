import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 991553 through 992576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval991552 : Range fixed 991552 128 := verified_hot (by decide +kernel)
private theorem interval991680 : Range fixed 991680 128 := verified_hot (by decide +kernel)
private theorem interval991808 : Range fixed 991808 128 := verified_hot (by decide +kernel)
private theorem interval991936 : Range fixed 991936 128 := verified_hot (by decide +kernel)
private theorem interval992064 : Range fixed 992064 128 := verified_hot (by decide +kernel)
private theorem interval992192 : Range fixed 992192 128 := verified_hot (by decide +kernel)
private theorem interval992320 : Range fixed 992320 128 := verified_hot (by decide +kernel)
private theorem interval992448 : Range fixed 992448 128 := verified_hot (by decide +kernel)

theorem page966 : Range fixed 991552 1024 :=
  (((interval991552.append interval991680).append (interval991808.append interval991936)).append ((interval992064.append interval992192).append (interval992320.append interval992448)))

end Sic4.Anchor.Replay.GraphTrace
