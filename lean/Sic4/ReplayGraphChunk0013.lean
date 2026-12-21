import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 15681 through 16704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval15680 : Range fixed 15680 128 := verified_hot (by decide +kernel)
private theorem interval15808 : Range fixed 15808 128 := verified_hot (by decide +kernel)
private theorem interval15936 : Range fixed 15936 128 := verified_hot (by decide +kernel)
private theorem interval16064 : Range fixed 16064 128 := verified_hot (by decide +kernel)
private theorem interval16192 : Range fixed 16192 128 := verified_hot (by decide +kernel)
private theorem interval16320 : Range fixed 16320 128 := verified_hot (by decide +kernel)
private theorem interval16448 : Range fixed 16448 128 := verified_hot (by decide +kernel)
private theorem interval16576 : Range fixed 16576 128 := verified_hot (by decide +kernel)

theorem page13 : Range fixed 15680 1024 :=
  (((interval15680.append interval15808).append (interval15936.append interval16064)).append ((interval16192.append interval16320).append (interval16448.append interval16576)))

end Sic4.Anchor.Replay.GraphTrace
