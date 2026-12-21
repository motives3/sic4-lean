import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 587073 through 588096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval587072 : Range fixed 587072 128 := verified_hot (by decide +kernel)
private theorem interval587200 : Range fixed 587200 128 := verified_hot (by decide +kernel)
private theorem interval587328 : Range fixed 587328 128 := verified_hot (by decide +kernel)
private theorem interval587456 : Range fixed 587456 128 := verified_hot (by decide +kernel)
private theorem interval587584 : Range fixed 587584 128 := verified_hot (by decide +kernel)
private theorem interval587712 : Range fixed 587712 128 := verified_hot (by decide +kernel)
private theorem interval587840 : Range fixed 587840 128 := verified_hot (by decide +kernel)
private theorem interval587968 : Range fixed 587968 128 := verified_hot (by decide +kernel)

theorem page571 : Range fixed 587072 1024 :=
  (((interval587072.append interval587200).append (interval587328.append interval587456)).append ((interval587584.append interval587712).append (interval587840.append interval587968)))

end Sic4.Anchor.Replay.GraphTrace
