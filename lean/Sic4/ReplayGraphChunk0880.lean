import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 903489 through 904512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval903488 : Range fixed 903488 128 := verified_hot (by decide +kernel)
private theorem interval903616 : Range fixed 903616 128 := verified_hot (by decide +kernel)
private theorem interval903744 : Range fixed 903744 128 := verified_hot (by decide +kernel)
private theorem interval903872 : Range fixed 903872 128 := verified_hot (by decide +kernel)
private theorem interval904000 : Range fixed 904000 128 := verified_hot (by decide +kernel)
private theorem interval904128 : Range fixed 904128 128 := verified_hot (by decide +kernel)
private theorem interval904256 : Range fixed 904256 128 := verified_hot (by decide +kernel)
private theorem interval904384 : Range fixed 904384 128 := verified_hot (by decide +kernel)

theorem page880 : Range fixed 903488 1024 :=
  (((interval903488.append interval903616).append (interval903744.append interval903872)).append ((interval904000.append interval904128).append (interval904256.append interval904384)))

end Sic4.Anchor.Replay.GraphTrace
