import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 691521 through 692544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval691520 : Range fixed 691520 128 := verified_hot (by decide +kernel)
private theorem interval691648 : Range fixed 691648 128 := verified_hot (by decide +kernel)
private theorem interval691776 : Range fixed 691776 128 := verified_hot (by decide +kernel)
private theorem interval691904 : Range fixed 691904 128 := verified_hot (by decide +kernel)
private theorem interval692032 : Range fixed 692032 128 := verified_hot (by decide +kernel)
private theorem interval692160 : Range fixed 692160 128 := verified_hot (by decide +kernel)
private theorem interval692288 : Range fixed 692288 128 := verified_hot (by decide +kernel)
private theorem interval692416 : Range fixed 692416 128 := verified_hot (by decide +kernel)

theorem page673 : Range fixed 691520 1024 :=
  (((interval691520.append interval691648).append (interval691776.append interval691904)).append ((interval692032.append interval692160).append (interval692288.append interval692416)))

end Sic4.Anchor.Replay.GraphTrace
