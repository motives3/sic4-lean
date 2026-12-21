import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 124225 through 125248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval124224 : Range fixed 124224 128 := verified_hot (by decide +kernel)
private theorem interval124352 : Range fixed 124352 128 := verified_hot (by decide +kernel)
private theorem interval124480 : Range fixed 124480 128 := verified_hot (by decide +kernel)
private theorem interval124608 : Range fixed 124608 128 := verified_hot (by decide +kernel)
private theorem interval124736 : Range fixed 124736 128 := verified_hot (by decide +kernel)
private theorem interval124864 : Range fixed 124864 128 := verified_hot (by decide +kernel)
private theorem interval124992 : Range fixed 124992 128 := verified_hot (by decide +kernel)
private theorem interval125120 : Range fixed 125120 128 := verified_hot (by decide +kernel)

theorem page119 : Range fixed 124224 1024 :=
  (((interval124224.append interval124352).append (interval124480.append interval124608)).append ((interval124736.append interval124864).append (interval124992.append interval125120)))

end Sic4.Anchor.Replay.GraphTrace
