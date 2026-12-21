import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 603457 through 604480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval603456 : Range fixed 603456 128 := verified_hot (by decide +kernel)
private theorem interval603584 : Range fixed 603584 128 := verified_hot (by decide +kernel)
private theorem interval603712 : Range fixed 603712 128 := verified_hot (by decide +kernel)
private theorem interval603840 : Range fixed 603840 128 := verified_hot (by decide +kernel)
private theorem interval603968 : Range fixed 603968 128 := verified_hot (by decide +kernel)
private theorem interval604096 : Range fixed 604096 128 := verified_hot (by decide +kernel)
private theorem interval604224 : Range fixed 604224 128 := verified_hot (by decide +kernel)
private theorem interval604352 : Range fixed 604352 128 := verified_hot (by decide +kernel)

theorem page587 : Range fixed 603456 1024 :=
  (((interval603456.append interval603584).append (interval603712.append interval603840)).append ((interval603968.append interval604096).append (interval604224.append interval604352)))

end Sic4.Anchor.Replay.GraphTrace
