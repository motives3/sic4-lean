import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 988481 through 989504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval988480 : Range fixed 988480 128 := verified_hot (by decide +kernel)
private theorem interval988608 : Range fixed 988608 128 := verified_hot (by decide +kernel)
private theorem interval988736 : Range fixed 988736 128 := verified_hot (by decide +kernel)
private theorem interval988864 : Range fixed 988864 128 := verified_hot (by decide +kernel)
private theorem interval988992 : Range fixed 988992 128 := verified_hot (by decide +kernel)
private theorem interval989120 : Range fixed 989120 128 := verified_hot (by decide +kernel)
private theorem interval989248 : Range fixed 989248 128 := verified_hot (by decide +kernel)
private theorem interval989376 : Range fixed 989376 128 := verified_hot (by decide +kernel)

theorem page963 : Range fixed 988480 1024 :=
  (((interval988480.append interval988608).append (interval988736.append interval988864)).append ((interval988992.append interval989120).append (interval989248.append interval989376)))

end Sic4.Anchor.Replay.GraphTrace
