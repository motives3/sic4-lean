import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1039681 through 1040704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1039680 : Range fixed 1039680 128 := verified_hot (by decide +kernel)
private theorem interval1039808 : Range fixed 1039808 128 := verified_hot (by decide +kernel)
private theorem interval1039936 : Range fixed 1039936 128 := verified_hot (by decide +kernel)
private theorem interval1040064 : Range fixed 1040064 128 := verified_hot (by decide +kernel)
private theorem interval1040192 : Range fixed 1040192 128 := verified_hot (by decide +kernel)
private theorem interval1040320 : Range fixed 1040320 128 := verified_hot (by decide +kernel)
private theorem interval1040448 : Range fixed 1040448 128 := verified_hot (by decide +kernel)
private theorem interval1040576 : Range fixed 1040576 128 := verified_hot (by decide +kernel)

theorem page1013 : Range fixed 1039680 1024 :=
  (((interval1039680.append interval1039808).append (interval1039936.append interval1040064)).append ((interval1040192.append interval1040320).append (interval1040448.append interval1040576)))

end Sic4.Anchor.Replay.GraphTrace
