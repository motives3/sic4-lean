import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 48449 through 49472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval48448 : Range fixed 48448 128 := verified_hot (by decide +kernel)
private theorem interval48576 : Range fixed 48576 128 := verified_hot (by decide +kernel)
private theorem interval48704 : Range fixed 48704 128 := verified_hot (by decide +kernel)
private theorem interval48832 : Range fixed 48832 128 := verified_hot (by decide +kernel)
private theorem interval48960 : Range fixed 48960 128 := verified_hot (by decide +kernel)
private theorem interval49088 : Range fixed 49088 128 := verified_hot (by decide +kernel)
private theorem interval49216 : Range fixed 49216 128 := verified_hot (by decide +kernel)
private theorem interval49344 : Range fixed 49344 128 := verified_hot (by decide +kernel)

theorem page45 : Range fixed 48448 1024 :=
  (((interval48448.append interval48576).append (interval48704.append interval48832)).append ((interval48960.append interval49088).append (interval49216.append interval49344)))

end Sic4.Anchor.Replay.GraphTrace
