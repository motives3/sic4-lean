import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 526657 through 527680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval526656 : Range fixed 526656 128 := verified_hot (by decide +kernel)
private theorem interval526784 : Range fixed 526784 128 := verified_hot (by decide +kernel)
private theorem interval526912 : Range fixed 526912 128 := verified_hot (by decide +kernel)
private theorem interval527040 : Range fixed 527040 128 := verified_hot (by decide +kernel)
private theorem interval527168 : Range fixed 527168 128 := verified_hot (by decide +kernel)
private theorem interval527296 : Range fixed 527296 128 := verified_hot (by decide +kernel)
private theorem interval527424 : Range fixed 527424 128 := verified_hot (by decide +kernel)
private theorem interval527552 : Range fixed 527552 128 := verified_hot (by decide +kernel)

theorem page512 : Range fixed 526656 1024 :=
  (((interval526656.append interval526784).append (interval526912.append interval527040)).append ((interval527168.append interval527296).append (interval527424.append interval527552)))

end Sic4.Anchor.Replay.GraphTrace
