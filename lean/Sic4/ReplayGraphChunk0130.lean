import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 135489 through 136512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval135488 : Range fixed 135488 128 := verified_hot (by decide +kernel)
private theorem interval135616 : Range fixed 135616 128 := verified_hot (by decide +kernel)
private theorem interval135744 : Range fixed 135744 128 := verified_hot (by decide +kernel)
private theorem interval135872 : Range fixed 135872 128 := verified_hot (by decide +kernel)
private theorem interval136000 : Range fixed 136000 128 := verified_hot (by decide +kernel)
private theorem interval136128 : Range fixed 136128 128 := verified_hot (by decide +kernel)
private theorem interval136256 : Range fixed 136256 128 := verified_hot (by decide +kernel)
private theorem interval136384 : Range fixed 136384 128 := verified_hot (by decide +kernel)

theorem page130 : Range fixed 135488 1024 :=
  (((interval135488.append interval135616).append (interval135744.append interval135872)).append ((interval136000.append interval136128).append (interval136256.append interval136384)))

end Sic4.Anchor.Replay.GraphTrace
