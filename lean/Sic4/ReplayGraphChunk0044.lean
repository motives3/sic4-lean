import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 47425 through 48448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval47424 : Range fixed 47424 128 := verified_hot (by decide +kernel)
private theorem interval47552 : Range fixed 47552 128 := verified_hot (by decide +kernel)
private theorem interval47680 : Range fixed 47680 128 := verified_hot (by decide +kernel)
private theorem interval47808 : Range fixed 47808 128 := verified_hot (by decide +kernel)
private theorem interval47936 : Range fixed 47936 128 := verified_hot (by decide +kernel)
private theorem interval48064 : Range fixed 48064 128 := verified_hot (by decide +kernel)
private theorem interval48192 : Range fixed 48192 128 := verified_hot (by decide +kernel)
private theorem interval48320 : Range fixed 48320 128 := verified_hot (by decide +kernel)

theorem page44 : Range fixed 47424 1024 :=
  (((interval47424.append interval47552).append (interval47680.append interval47808)).append ((interval47936.append interval48064).append (interval48192.append interval48320)))

end Sic4.Anchor.Replay.GraphTrace
