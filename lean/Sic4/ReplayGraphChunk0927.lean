import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 951617 through 952640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval951616 : Range fixed 951616 128 := verified_hot (by decide +kernel)
private theorem interval951744 : Range fixed 951744 128 := verified_hot (by decide +kernel)
private theorem interval951872 : Range fixed 951872 128 := verified_hot (by decide +kernel)
private theorem interval952000 : Range fixed 952000 128 := verified_hot (by decide +kernel)
private theorem interval952128 : Range fixed 952128 128 := verified_hot (by decide +kernel)
private theorem interval952256 : Range fixed 952256 128 := verified_hot (by decide +kernel)
private theorem interval952384 : Range fixed 952384 128 := verified_hot (by decide +kernel)
private theorem interval952512 : Range fixed 952512 128 := verified_hot (by decide +kernel)

theorem page927 : Range fixed 951616 1024 :=
  (((interval951616.append interval951744).append (interval951872.append interval952000)).append ((interval952128.append interval952256).append (interval952384.append interval952512)))

end Sic4.Anchor.Replay.GraphTrace
