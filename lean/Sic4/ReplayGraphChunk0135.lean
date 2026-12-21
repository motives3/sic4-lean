import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 140609 through 141632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval140608 : Range fixed 140608 128 := verified_hot (by decide +kernel)
private theorem interval140736 : Range fixed 140736 128 := verified_hot (by decide +kernel)
private theorem interval140864 : Range fixed 140864 128 := verified_hot (by decide +kernel)
private theorem interval140992 : Range fixed 140992 128 := verified_hot (by decide +kernel)
private theorem interval141120 : Range fixed 141120 128 := verified_hot (by decide +kernel)
private theorem interval141248 : Range fixed 141248 128 := verified_hot (by decide +kernel)
private theorem interval141376 : Range fixed 141376 128 := verified_hot (by decide +kernel)
private theorem interval141504 : Range fixed 141504 128 := verified_hot (by decide +kernel)

theorem page135 : Range fixed 140608 1024 :=
  (((interval140608.append interval140736).append (interval140864.append interval140992)).append ((interval141120.append interval141248).append (interval141376.append interval141504)))

end Sic4.Anchor.Replay.GraphTrace
