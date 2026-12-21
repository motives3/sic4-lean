import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 677185 through 678208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval677184 : Range fixed 677184 128 := verified_hot (by decide +kernel)
private theorem interval677312 : Range fixed 677312 128 := verified_hot (by decide +kernel)
private theorem interval677440 : Range fixed 677440 128 := verified_hot (by decide +kernel)
private theorem interval677568 : Range fixed 677568 128 := verified_hot (by decide +kernel)
private theorem interval677696 : Range fixed 677696 128 := verified_hot (by decide +kernel)
private theorem interval677824 : Range fixed 677824 128 := verified_hot (by decide +kernel)
private theorem interval677952 : Range fixed 677952 128 := verified_hot (by decide +kernel)
private theorem interval678080 : Range fixed 678080 128 := verified_hot (by decide +kernel)

theorem page659 : Range fixed 677184 1024 :=
  (((interval677184.append interval677312).append (interval677440.append interval677568)).append ((interval677696.append interval677824).append (interval677952.append interval678080)))

end Sic4.Anchor.Replay.GraphTrace
