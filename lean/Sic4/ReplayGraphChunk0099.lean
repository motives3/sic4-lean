import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 103745 through 104768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval103744 : Range fixed 103744 128 := verified_hot (by decide +kernel)
private theorem interval103872 : Range fixed 103872 128 := verified_hot (by decide +kernel)
private theorem interval104000 : Range fixed 104000 128 := verified_hot (by decide +kernel)
private theorem interval104128 : Range fixed 104128 128 := verified_hot (by decide +kernel)
private theorem interval104256 : Range fixed 104256 128 := verified_hot (by decide +kernel)
private theorem interval104384 : Range fixed 104384 128 := verified_hot (by decide +kernel)
private theorem interval104512 : Range fixed 104512 128 := verified_hot (by decide +kernel)
private theorem interval104640 : Range fixed 104640 128 := verified_hot (by decide +kernel)

theorem page99 : Range fixed 103744 1024 :=
  (((interval103744.append interval103872).append (interval104000.append interval104128)).append ((interval104256.append interval104384).append (interval104512.append interval104640)))

end Sic4.Anchor.Replay.GraphTrace
