import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 966977 through 968000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval966976 : Range fixed 966976 128 := verified_hot (by decide +kernel)
private theorem interval967104 : Range fixed 967104 128 := verified_hot (by decide +kernel)
private theorem interval967232 : Range fixed 967232 128 := verified_hot (by decide +kernel)
private theorem interval967360 : Range fixed 967360 128 := verified_hot (by decide +kernel)
private theorem interval967488 : Range fixed 967488 128 := verified_hot (by decide +kernel)
private theorem interval967616 : Range fixed 967616 128 := verified_hot (by decide +kernel)
private theorem interval967744 : Range fixed 967744 128 := verified_hot (by decide +kernel)
private theorem interval967872 : Range fixed 967872 128 := verified_hot (by decide +kernel)

theorem page942 : Range fixed 966976 1024 :=
  (((interval966976.append interval967104).append (interval967232.append interval967360)).append ((interval967488.append interval967616).append (interval967744.append interval967872)))

end Sic4.Anchor.Replay.GraphTrace
