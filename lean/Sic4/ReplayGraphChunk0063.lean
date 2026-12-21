import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 66881 through 67904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval66880 : Range fixed 66880 128 := verified_hot (by decide +kernel)
private theorem interval67008 : Range fixed 67008 128 := verified_hot (by decide +kernel)
private theorem interval67136 : Range fixed 67136 128 := verified_hot (by decide +kernel)
private theorem interval67264 : Range fixed 67264 128 := verified_hot (by decide +kernel)
private theorem interval67392 : Range fixed 67392 128 := verified_hot (by decide +kernel)
private theorem interval67520 : Range fixed 67520 128 := verified_hot (by decide +kernel)
private theorem interval67648 : Range fixed 67648 128 := verified_hot (by decide +kernel)
private theorem interval67776 : Range fixed 67776 128 := verified_hot (by decide +kernel)

theorem page63 : Range fixed 66880 1024 :=
  (((interval66880.append interval67008).append (interval67136.append interval67264)).append ((interval67392.append interval67520).append (interval67648.append interval67776)))

end Sic4.Anchor.Replay.GraphTrace
