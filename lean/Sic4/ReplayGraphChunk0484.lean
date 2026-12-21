import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 497985 through 499008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval497984 : Range fixed 497984 128 := verified_hot (by decide +kernel)
private theorem interval498112 : Range fixed 498112 128 := verified_hot (by decide +kernel)
private theorem interval498240 : Range fixed 498240 128 := verified_hot (by decide +kernel)
private theorem interval498368 : Range fixed 498368 128 := verified_hot (by decide +kernel)
private theorem interval498496 : Range fixed 498496 128 := verified_hot (by decide +kernel)
private theorem interval498624 : Range fixed 498624 128 := verified_hot (by decide +kernel)
private theorem interval498752 : Range fixed 498752 128 := verified_hot (by decide +kernel)
private theorem interval498880 : Range fixed 498880 128 := verified_hot (by decide +kernel)

theorem page484 : Range fixed 497984 1024 :=
  (((interval497984.append interval498112).append (interval498240.append interval498368)).append ((interval498496.append interval498624).append (interval498752.append interval498880)))

end Sic4.Anchor.Replay.GraphTrace
