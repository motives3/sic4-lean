import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 591169 through 592192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval591168 : Range fixed 591168 128 := verified_hot (by decide +kernel)
private theorem interval591296 : Range fixed 591296 128 := verified_hot (by decide +kernel)
private theorem interval591424 : Range fixed 591424 128 := verified_hot (by decide +kernel)
private theorem interval591552 : Range fixed 591552 128 := verified_hot (by decide +kernel)
private theorem interval591680 : Range fixed 591680 128 := verified_hot (by decide +kernel)
private theorem interval591808 : Range fixed 591808 128 := verified_hot (by decide +kernel)
private theorem interval591936 : Range fixed 591936 128 := verified_hot (by decide +kernel)
private theorem interval592064 : Range fixed 592064 128 := verified_hot (by decide +kernel)

theorem page575 : Range fixed 591168 1024 :=
  (((interval591168.append interval591296).append (interval591424.append interval591552)).append ((interval591680.append interval591808).append (interval591936.append interval592064)))

end Sic4.Anchor.Replay.GraphTrace
