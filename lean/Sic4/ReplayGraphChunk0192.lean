import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 198977 through 200000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval198976 : Range fixed 198976 128 := verified_hot (by decide +kernel)
private theorem interval199104 : Range fixed 199104 128 := verified_hot (by decide +kernel)
private theorem interval199232 : Range fixed 199232 128 := verified_hot (by decide +kernel)
private theorem interval199360 : Range fixed 199360 128 := verified_hot (by decide +kernel)
private theorem interval199488 : Range fixed 199488 128 := verified_hot (by decide +kernel)
private theorem interval199616 : Range fixed 199616 128 := verified_hot (by decide +kernel)
private theorem interval199744 : Range fixed 199744 128 := verified_hot (by decide +kernel)
private theorem interval199872 : Range fixed 199872 128 := verified_hot (by decide +kernel)

theorem page192 : Range fixed 198976 1024 :=
  (((interval198976.append interval199104).append (interval199232.append interval199360)).append ((interval199488.append interval199616).append (interval199744.append interval199872)))

end Sic4.Anchor.Replay.GraphTrace
