import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 993601 through 994624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval993600 : Range fixed 993600 128 := verified_hot (by decide +kernel)
private theorem interval993728 : Range fixed 993728 128 := verified_hot (by decide +kernel)
private theorem interval993856 : Range fixed 993856 128 := verified_hot (by decide +kernel)
private theorem interval993984 : Range fixed 993984 128 := verified_hot (by decide +kernel)
private theorem interval994112 : Range fixed 994112 128 := verified_hot (by decide +kernel)
private theorem interval994240 : Range fixed 994240 128 := verified_hot (by decide +kernel)
private theorem interval994368 : Range fixed 994368 128 := verified_hot (by decide +kernel)
private theorem interval994496 : Range fixed 994496 128 := verified_hot (by decide +kernel)

theorem page968 : Range fixed 993600 1024 :=
  (((interval993600.append interval993728).append (interval993856.append interval993984)).append ((interval994112.append interval994240).append (interval994368.append interval994496)))

end Sic4.Anchor.Replay.GraphTrace
