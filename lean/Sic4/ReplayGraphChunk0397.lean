import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 408897 through 409920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval408896 : Range fixed 408896 128 := verified_hot (by decide +kernel)
private theorem interval409024 : Range fixed 409024 128 := verified_hot (by decide +kernel)
private theorem interval409152 : Range fixed 409152 128 := verified_hot (by decide +kernel)
private theorem interval409280 : Range fixed 409280 128 := verified_hot (by decide +kernel)
private theorem interval409408 : Range fixed 409408 128 := verified_hot (by decide +kernel)
private theorem interval409536 : Range fixed 409536 128 := verified_hot (by decide +kernel)
private theorem interval409664 : Range fixed 409664 128 := verified_hot (by decide +kernel)
private theorem interval409792 : Range fixed 409792 128 := verified_hot (by decide +kernel)

theorem page397 : Range fixed 408896 1024 :=
  (((interval408896.append interval409024).append (interval409152.append interval409280)).append ((interval409408.append interval409536).append (interval409664.append interval409792)))

end Sic4.Anchor.Replay.GraphTrace
