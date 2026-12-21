import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 481601 through 482624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval481600 : Range fixed 481600 128 := verified_hot (by decide +kernel)
private theorem interval481728 : Range fixed 481728 128 := verified_hot (by decide +kernel)
private theorem interval481856 : Range fixed 481856 128 := verified_hot (by decide +kernel)
private theorem interval481984 : Range fixed 481984 128 := verified_hot (by decide +kernel)
private theorem interval482112 : Range fixed 482112 128 := verified_hot (by decide +kernel)
private theorem interval482240 : Range fixed 482240 128 := verified_hot (by decide +kernel)
private theorem interval482368 : Range fixed 482368 128 := verified_hot (by decide +kernel)
private theorem interval482496 : Range fixed 482496 128 := verified_hot (by decide +kernel)

theorem page468 : Range fixed 481600 1024 :=
  (((interval481600.append interval481728).append (interval481856.append interval481984)).append ((interval482112.append interval482240).append (interval482368.append interval482496)))

end Sic4.Anchor.Replay.GraphTrace
