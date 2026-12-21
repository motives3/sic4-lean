import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 368961 through 369984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval368960 : Range fixed 368960 128 := verified_hot (by decide +kernel)
private theorem interval369088 : Range fixed 369088 128 := verified_hot (by decide +kernel)
private theorem interval369216 : Range fixed 369216 128 := verified_hot (by decide +kernel)
private theorem interval369344 : Range fixed 369344 128 := verified_hot (by decide +kernel)
private theorem interval369472 : Range fixed 369472 128 := verified_hot (by decide +kernel)
private theorem interval369600 : Range fixed 369600 128 := verified_hot (by decide +kernel)
private theorem interval369728 : Range fixed 369728 128 := verified_hot (by decide +kernel)
private theorem interval369856 : Range fixed 369856 128 := verified_hot (by decide +kernel)

theorem page358 : Range fixed 368960 1024 :=
  (((interval368960.append interval369088).append (interval369216.append interval369344)).append ((interval369472.append interval369600).append (interval369728.append interval369856)))

end Sic4.Anchor.Replay.GraphTrace
