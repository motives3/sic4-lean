import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 244033 through 245056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval244032 : Range fixed 244032 128 := verified_hot (by decide +kernel)
private theorem interval244160 : Range fixed 244160 128 := verified_hot (by decide +kernel)
private theorem interval244288 : Range fixed 244288 128 := verified_hot (by decide +kernel)
private theorem interval244416 : Range fixed 244416 128 := verified_hot (by decide +kernel)
private theorem interval244544 : Range fixed 244544 128 := verified_hot (by decide +kernel)
private theorem interval244672 : Range fixed 244672 128 := verified_hot (by decide +kernel)
private theorem interval244800 : Range fixed 244800 128 := verified_hot (by decide +kernel)
private theorem interval244928 : Range fixed 244928 128 := verified_hot (by decide +kernel)

theorem page236 : Range fixed 244032 1024 :=
  (((interval244032.append interval244160).append (interval244288.append interval244416)).append ((interval244544.append interval244672).append (interval244800.append interval244928)))

end Sic4.Anchor.Replay.GraphTrace
