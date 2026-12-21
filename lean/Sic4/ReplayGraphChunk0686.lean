import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 704833 through 705856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval704832 : Range fixed 704832 128 := verified_hot (by decide +kernel)
private theorem interval704960 : Range fixed 704960 128 := verified_hot (by decide +kernel)
private theorem interval705088 : Range fixed 705088 128 := verified_hot (by decide +kernel)
private theorem interval705216 : Range fixed 705216 128 := verified_hot (by decide +kernel)
private theorem interval705344 : Range fixed 705344 128 := verified_hot (by decide +kernel)
private theorem interval705472 : Range fixed 705472 128 := verified_hot (by decide +kernel)
private theorem interval705600 : Range fixed 705600 128 := verified_hot (by decide +kernel)
private theorem interval705728 : Range fixed 705728 128 := verified_hot (by decide +kernel)

theorem page686 : Range fixed 704832 1024 :=
  (((interval704832.append interval704960).append (interval705088.append interval705216)).append ((interval705344.append interval705472).append (interval705600.append interval705728)))

end Sic4.Anchor.Replay.GraphTrace
