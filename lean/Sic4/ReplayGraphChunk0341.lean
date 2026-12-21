import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 351553 through 352576. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval351552 : Range fixed 351552 128 := verified_hot (by decide +kernel)
private theorem interval351680 : Range fixed 351680 128 := verified_hot (by decide +kernel)
private theorem interval351808 : Range fixed 351808 128 := verified_hot (by decide +kernel)
private theorem interval351936 : Range fixed 351936 128 := verified_hot (by decide +kernel)
private theorem interval352064 : Range fixed 352064 128 := verified_hot (by decide +kernel)
private theorem interval352192 : Range fixed 352192 128 := verified_hot (by decide +kernel)
private theorem interval352320 : Range fixed 352320 128 := verified_hot (by decide +kernel)
private theorem interval352448 : Range fixed 352448 128 := verified_hot (by decide +kernel)

theorem page341 : Range fixed 351552 1024 :=
  (((interval351552.append interval351680).append (interval351808.append interval351936)).append ((interval352064.append interval352192).append (interval352320.append interval352448)))

end Sic4.Anchor.Replay.GraphTrace
