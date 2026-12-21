import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 167233 through 168256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval167232 : Range fixed 167232 128 := verified_hot (by decide +kernel)
private theorem interval167360 : Range fixed 167360 128 := verified_hot (by decide +kernel)
private theorem interval167488 : Range fixed 167488 128 := verified_hot (by decide +kernel)
private theorem interval167616 : Range fixed 167616 128 := verified_hot (by decide +kernel)
private theorem interval167744 : Range fixed 167744 128 := verified_hot (by decide +kernel)
private theorem interval167872 : Range fixed 167872 128 := verified_hot (by decide +kernel)
private theorem interval168000 : Range fixed 168000 128 := verified_hot (by decide +kernel)
private theorem interval168128 : Range fixed 168128 128 := verified_hot (by decide +kernel)

theorem page161 : Range fixed 167232 1024 :=
  (((interval167232.append interval167360).append (interval167488.append interval167616)).append ((interval167744.append interval167872).append (interval168000.append interval168128)))

end Sic4.Anchor.Replay.GraphTrace
