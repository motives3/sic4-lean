import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 676161 through 677184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval676160 : Range fixed 676160 128 := verified_hot (by decide +kernel)
private theorem interval676288 : Range fixed 676288 128 := verified_hot (by decide +kernel)
private theorem interval676416 : Range fixed 676416 128 := verified_hot (by decide +kernel)
private theorem interval676544 : Range fixed 676544 128 := verified_hot (by decide +kernel)
private theorem interval676672 : Range fixed 676672 128 := verified_hot (by decide +kernel)
private theorem interval676800 : Range fixed 676800 128 := verified_hot (by decide +kernel)
private theorem interval676928 : Range fixed 676928 128 := verified_hot (by decide +kernel)
private theorem interval677056 : Range fixed 677056 128 := verified_hot (by decide +kernel)

theorem page658 : Range fixed 676160 1024 :=
  (((interval676160.append interval676288).append (interval676416.append interval676544)).append ((interval676672.append interval676800).append (interval676928.append interval677056)))

end Sic4.Anchor.Replay.GraphTrace
