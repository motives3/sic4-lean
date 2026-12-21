import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 530753 through 531776. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval530752 : Range fixed 530752 128 := verified_hot (by decide +kernel)
private theorem interval530880 : Range fixed 530880 128 := verified_hot (by decide +kernel)
private theorem interval531008 : Range fixed 531008 128 := verified_hot (by decide +kernel)
private theorem interval531136 : Range fixed 531136 128 := verified_hot (by decide +kernel)
private theorem interval531264 : Range fixed 531264 128 := verified_hot (by decide +kernel)
private theorem interval531392 : Range fixed 531392 128 := verified_hot (by decide +kernel)
private theorem interval531520 : Range fixed 531520 128 := verified_hot (by decide +kernel)
private theorem interval531648 : Range fixed 531648 128 := verified_hot (by decide +kernel)

theorem page516 : Range fixed 530752 1024 :=
  (((interval530752.append interval530880).append (interval531008.append interval531136)).append ((interval531264.append interval531392).append (interval531520.append interval531648)))

end Sic4.Anchor.Replay.GraphTrace
