import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 293185 through 294208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval293184 : Range fixed 293184 128 := verified_hot (by decide +kernel)
private theorem interval293312 : Range fixed 293312 128 := verified_hot (by decide +kernel)
private theorem interval293440 : Range fixed 293440 128 := verified_hot (by decide +kernel)
private theorem interval293568 : Range fixed 293568 128 := verified_hot (by decide +kernel)
private theorem interval293696 : Range fixed 293696 128 := verified_hot (by decide +kernel)
private theorem interval293824 : Range fixed 293824 128 := verified_hot (by decide +kernel)
private theorem interval293952 : Range fixed 293952 128 := verified_hot (by decide +kernel)
private theorem interval294080 : Range fixed 294080 128 := verified_hot (by decide +kernel)

theorem page284 : Range fixed 293184 1024 :=
  (((interval293184.append interval293312).append (interval293440.append interval293568)).append ((interval293696.append interval293824).append (interval293952.append interval294080)))

end Sic4.Anchor.Replay.GraphTrace
