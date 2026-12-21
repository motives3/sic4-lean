import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 243009 through 244032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval243008 : Range fixed 243008 128 := verified_hot (by decide +kernel)
private theorem interval243136 : Range fixed 243136 128 := verified_hot (by decide +kernel)
private theorem interval243264 : Range fixed 243264 128 := verified_hot (by decide +kernel)
private theorem interval243392 : Range fixed 243392 128 := verified_hot (by decide +kernel)
private theorem interval243520 : Range fixed 243520 128 := verified_hot (by decide +kernel)
private theorem interval243648 : Range fixed 243648 128 := verified_hot (by decide +kernel)
private theorem interval243776 : Range fixed 243776 128 := verified_hot (by decide +kernel)
private theorem interval243904 : Range fixed 243904 128 := verified_hot (by decide +kernel)

theorem page235 : Range fixed 243008 1024 :=
  (((interval243008.append interval243136).append (interval243264.append interval243392)).append ((interval243520.append interval243648).append (interval243776.append interval243904)))

end Sic4.Anchor.Replay.GraphTrace
