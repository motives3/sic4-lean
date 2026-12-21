import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 123201 through 124224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval123200 : Range fixed 123200 128 := verified_hot (by decide +kernel)
private theorem interval123328 : Range fixed 123328 128 := verified_hot (by decide +kernel)
private theorem interval123456 : Range fixed 123456 128 := verified_hot (by decide +kernel)
private theorem interval123584 : Range fixed 123584 128 := verified_hot (by decide +kernel)
private theorem interval123712 : Range fixed 123712 128 := verified_hot (by decide +kernel)
private theorem interval123840 : Range fixed 123840 128 := verified_hot (by decide +kernel)
private theorem interval123968 : Range fixed 123968 128 := verified_hot (by decide +kernel)
private theorem interval124096 : Range fixed 124096 128 := verified_hot (by decide +kernel)

theorem page118 : Range fixed 123200 1024 :=
  (((interval123200.append interval123328).append (interval123456.append interval123584)).append ((interval123712.append interval123840).append (interval123968.append interval124096)))

end Sic4.Anchor.Replay.GraphTrace
