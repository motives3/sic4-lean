import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 356673 through 357696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval356672 : Range fixed 356672 128 := verified_hot (by decide +kernel)
private theorem interval356800 : Range fixed 356800 128 := verified_hot (by decide +kernel)
private theorem interval356928 : Range fixed 356928 128 := verified_hot (by decide +kernel)
private theorem interval357056 : Range fixed 357056 128 := verified_hot (by decide +kernel)
private theorem interval357184 : Range fixed 357184 128 := verified_hot (by decide +kernel)
private theorem interval357312 : Range fixed 357312 128 := verified_hot (by decide +kernel)
private theorem interval357440 : Range fixed 357440 128 := verified_hot (by decide +kernel)
private theorem interval357568 : Range fixed 357568 128 := verified_hot (by decide +kernel)

theorem page346 : Range fixed 356672 1024 :=
  (((interval356672.append interval356800).append (interval356928.append interval357056)).append ((interval357184.append interval357312).append (interval357440.append interval357568)))

end Sic4.Anchor.Replay.GraphTrace
