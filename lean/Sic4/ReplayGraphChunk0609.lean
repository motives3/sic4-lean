import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 625985 through 627008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval625984 : Range fixed 625984 128 := verified_hot (by decide +kernel)
private theorem interval626112 : Range fixed 626112 128 := verified_hot (by decide +kernel)
private theorem interval626240 : Range fixed 626240 128 := verified_hot (by decide +kernel)
private theorem interval626368 : Range fixed 626368 128 := verified_hot (by decide +kernel)
private theorem interval626496 : Range fixed 626496 128 := verified_hot (by decide +kernel)
private theorem interval626624 : Range fixed 626624 128 := verified_hot (by decide +kernel)
private theorem interval626752 : Range fixed 626752 128 := verified_hot (by decide +kernel)
private theorem interval626880 : Range fixed 626880 128 := verified_hot (by decide +kernel)

theorem page609 : Range fixed 625984 1024 :=
  (((interval625984.append interval626112).append (interval626240.append interval626368)).append ((interval626496.append interval626624).append (interval626752.append interval626880)))

end Sic4.Anchor.Replay.GraphTrace
