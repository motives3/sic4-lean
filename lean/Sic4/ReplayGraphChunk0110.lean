import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 115009 through 116032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval115008 : Range fixed 115008 128 := verified_hot (by decide +kernel)
private theorem interval115136 : Range fixed 115136 128 := verified_hot (by decide +kernel)
private theorem interval115264 : Range fixed 115264 128 := verified_hot (by decide +kernel)
private theorem interval115392 : Range fixed 115392 128 := verified_hot (by decide +kernel)
private theorem interval115520 : Range fixed 115520 128 := verified_hot (by decide +kernel)
private theorem interval115648 : Range fixed 115648 128 := verified_hot (by decide +kernel)
private theorem interval115776 : Range fixed 115776 128 := verified_hot (by decide +kernel)
private theorem interval115904 : Range fixed 115904 128 := verified_hot (by decide +kernel)

theorem page110 : Range fixed 115008 1024 :=
  (((interval115008.append interval115136).append (interval115264.append interval115392)).append ((interval115520.append interval115648).append (interval115776.append interval115904)))

end Sic4.Anchor.Replay.GraphTrace
