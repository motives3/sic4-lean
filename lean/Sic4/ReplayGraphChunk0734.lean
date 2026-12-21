import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 753985 through 755008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval753984 : Range fixed 753984 128 := verified_hot (by decide +kernel)
private theorem interval754112 : Range fixed 754112 128 := verified_hot (by decide +kernel)
private theorem interval754240 : Range fixed 754240 128 := verified_hot (by decide +kernel)
private theorem interval754368 : Range fixed 754368 128 := verified_hot (by decide +kernel)
private theorem interval754496 : Range fixed 754496 128 := verified_hot (by decide +kernel)
private theorem interval754624 : Range fixed 754624 128 := verified_hot (by decide +kernel)
private theorem interval754752 : Range fixed 754752 128 := verified_hot (by decide +kernel)
private theorem interval754880 : Range fixed 754880 128 := verified_hot (by decide +kernel)

theorem page734 : Range fixed 753984 1024 :=
  (((interval753984.append interval754112).append (interval754240.append interval754368)).append ((interval754496.append interval754624).append (interval754752.append interval754880)))

end Sic4.Anchor.Replay.GraphTrace
