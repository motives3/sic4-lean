import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 860481 through 861504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval860480 : Range fixed 860480 128 := verified_hot (by decide +kernel)
private theorem interval860608 : Range fixed 860608 128 := verified_hot (by decide +kernel)
private theorem interval860736 : Range fixed 860736 128 := verified_hot (by decide +kernel)
private theorem interval860864 : Range fixed 860864 128 := verified_hot (by decide +kernel)
private theorem interval860992 : Range fixed 860992 128 := verified_hot (by decide +kernel)
private theorem interval861120 : Range fixed 861120 128 := verified_hot (by decide +kernel)
private theorem interval861248 : Range fixed 861248 128 := verified_hot (by decide +kernel)
private theorem interval861376 : Range fixed 861376 128 := verified_hot (by decide +kernel)

theorem page838 : Range fixed 860480 1024 :=
  (((interval860480.append interval860608).append (interval860736.append interval860864)).append ((interval860992.append interval861120).append (interval861248.append interval861376)))

end Sic4.Anchor.Replay.GraphTrace
