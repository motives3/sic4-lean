import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 506177 through 507200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval506176 : Range fixed 506176 128 := verified_hot (by decide +kernel)
private theorem interval506304 : Range fixed 506304 128 := verified_hot (by decide +kernel)
private theorem interval506432 : Range fixed 506432 128 := verified_hot (by decide +kernel)
private theorem interval506560 : Range fixed 506560 128 := verified_hot (by decide +kernel)
private theorem interval506688 : Range fixed 506688 128 := verified_hot (by decide +kernel)
private theorem interval506816 : Range fixed 506816 128 := verified_hot (by decide +kernel)
private theorem interval506944 : Range fixed 506944 128 := verified_hot (by decide +kernel)
private theorem interval507072 : Range fixed 507072 128 := verified_hot (by decide +kernel)

theorem page492 : Range fixed 506176 1024 :=
  (((interval506176.append interval506304).append (interval506432.append interval506560)).append ((interval506688.append interval506816).append (interval506944.append interval507072)))

end Sic4.Anchor.Replay.GraphTrace
