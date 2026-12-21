import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 985409 through 986432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval985408 : Range fixed 985408 128 := verified_hot (by decide +kernel)
private theorem interval985536 : Range fixed 985536 128 := verified_hot (by decide +kernel)
private theorem interval985664 : Range fixed 985664 128 := verified_hot (by decide +kernel)
private theorem interval985792 : Range fixed 985792 128 := verified_hot (by decide +kernel)
private theorem interval985920 : Range fixed 985920 128 := verified_hot (by decide +kernel)
private theorem interval986048 : Range fixed 986048 128 := verified_hot (by decide +kernel)
private theorem interval986176 : Range fixed 986176 128 := verified_hot (by decide +kernel)
private theorem interval986304 : Range fixed 986304 128 := verified_hot (by decide +kernel)

theorem page960 : Range fixed 985408 1024 :=
  (((interval985408.append interval985536).append (interval985664.append interval985792)).append ((interval985920.append interval986048).append (interval986176.append interval986304)))

end Sic4.Anchor.Replay.GraphTrace
