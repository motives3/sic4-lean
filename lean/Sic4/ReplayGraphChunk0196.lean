import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 203073 through 204096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval203072 : Range fixed 203072 128 := verified_hot (by decide +kernel)
private theorem interval203200 : Range fixed 203200 128 := verified_hot (by decide +kernel)
private theorem interval203328 : Range fixed 203328 128 := verified_hot (by decide +kernel)
private theorem interval203456 : Range fixed 203456 128 := verified_hot (by decide +kernel)
private theorem interval203584 : Range fixed 203584 128 := verified_hot (by decide +kernel)
private theorem interval203712 : Range fixed 203712 128 := verified_hot (by decide +kernel)
private theorem interval203840 : Range fixed 203840 128 := verified_hot (by decide +kernel)
private theorem interval203968 : Range fixed 203968 128 := verified_hot (by decide +kernel)

theorem page196 : Range fixed 203072 1024 :=
  (((interval203072.append interval203200).append (interval203328.append interval203456)).append ((interval203584.append interval203712).append (interval203840.append interval203968)))

end Sic4.Anchor.Replay.GraphTrace
