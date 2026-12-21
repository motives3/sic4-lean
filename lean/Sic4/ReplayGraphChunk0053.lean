import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 56641 through 57664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval56640 : Range fixed 56640 128 := verified_hot (by decide +kernel)
private theorem interval56768 : Range fixed 56768 128 := verified_hot (by decide +kernel)
private theorem interval56896 : Range fixed 56896 128 := verified_hot (by decide +kernel)
private theorem interval57024 : Range fixed 57024 128 := verified_hot (by decide +kernel)
private theorem interval57152 : Range fixed 57152 128 := verified_hot (by decide +kernel)
private theorem interval57280 : Range fixed 57280 128 := verified_hot (by decide +kernel)
private theorem interval57408 : Range fixed 57408 128 := verified_hot (by decide +kernel)
private theorem interval57536 : Range fixed 57536 128 := verified_hot (by decide +kernel)

theorem page53 : Range fixed 56640 1024 :=
  (((interval56640.append interval56768).append (interval56896.append interval57024)).append ((interval57152.append interval57280).append (interval57408.append interval57536)))

end Sic4.Anchor.Replay.GraphTrace
