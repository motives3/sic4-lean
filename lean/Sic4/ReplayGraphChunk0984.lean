import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1009985 through 1011008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1009984 : Range fixed 1009984 128 := verified_hot (by decide +kernel)
private theorem interval1010112 : Range fixed 1010112 128 := verified_hot (by decide +kernel)
private theorem interval1010240 : Range fixed 1010240 128 := verified_hot (by decide +kernel)
private theorem interval1010368 : Range fixed 1010368 128 := verified_hot (by decide +kernel)
private theorem interval1010496 : Range fixed 1010496 128 := verified_hot (by decide +kernel)
private theorem interval1010624 : Range fixed 1010624 128 := verified_hot (by decide +kernel)
private theorem interval1010752 : Range fixed 1010752 128 := verified_hot (by decide +kernel)
private theorem interval1010880 : Range fixed 1010880 128 := verified_hot (by decide +kernel)

theorem page984 : Range fixed 1009984 1024 :=
  (((interval1009984.append interval1010112).append (interval1010240.append interval1010368)).append ((interval1010496.append interval1010624).append (interval1010752.append interval1010880)))

end Sic4.Anchor.Replay.GraphTrace
