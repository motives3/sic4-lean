import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 865601 through 866624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval865600 : Range fixed 865600 128 := verified_hot (by decide +kernel)
private theorem interval865728 : Range fixed 865728 128 := verified_hot (by decide +kernel)
private theorem interval865856 : Range fixed 865856 128 := verified_hot (by decide +kernel)
private theorem interval865984 : Range fixed 865984 128 := verified_hot (by decide +kernel)
private theorem interval866112 : Range fixed 866112 128 := verified_hot (by decide +kernel)
private theorem interval866240 : Range fixed 866240 128 := verified_hot (by decide +kernel)
private theorem interval866368 : Range fixed 866368 128 := verified_hot (by decide +kernel)
private theorem interval866496 : Range fixed 866496 128 := verified_hot (by decide +kernel)

theorem page843 : Range fixed 865600 1024 :=
  (((interval865600.append interval865728).append (interval865856.append interval865984)).append ((interval866112.append interval866240).append (interval866368.append interval866496)))

end Sic4.Anchor.Replay.GraphTrace
