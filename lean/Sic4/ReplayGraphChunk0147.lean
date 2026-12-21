import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 152897 through 153920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval152896 : Range fixed 152896 128 := verified_hot (by decide +kernel)
private theorem interval153024 : Range fixed 153024 128 := verified_hot (by decide +kernel)
private theorem interval153152 : Range fixed 153152 128 := verified_hot (by decide +kernel)
private theorem interval153280 : Range fixed 153280 128 := verified_hot (by decide +kernel)
private theorem interval153408 : Range fixed 153408 128 := verified_hot (by decide +kernel)
private theorem interval153536 : Range fixed 153536 128 := verified_hot (by decide +kernel)
private theorem interval153664 : Range fixed 153664 128 := verified_hot (by decide +kernel)
private theorem interval153792 : Range fixed 153792 128 := verified_hot (by decide +kernel)

theorem page147 : Range fixed 152896 1024 :=
  (((interval152896.append interval153024).append (interval153152.append interval153280)).append ((interval153408.append interval153536).append (interval153664.append interval153792)))

end Sic4.Anchor.Replay.GraphTrace
