import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 770369 through 771392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval770368 : Range fixed 770368 128 := verified_hot (by decide +kernel)
private theorem interval770496 : Range fixed 770496 128 := verified_hot (by decide +kernel)
private theorem interval770624 : Range fixed 770624 128 := verified_hot (by decide +kernel)
private theorem interval770752 : Range fixed 770752 128 := verified_hot (by decide +kernel)
private theorem interval770880 : Range fixed 770880 128 := verified_hot (by decide +kernel)
private theorem interval771008 : Range fixed 771008 128 := verified_hot (by decide +kernel)
private theorem interval771136 : Range fixed 771136 128 := verified_hot (by decide +kernel)
private theorem interval771264 : Range fixed 771264 128 := verified_hot (by decide +kernel)

theorem page750 : Range fixed 770368 1024 :=
  (((interval770368.append interval770496).append (interval770624.append interval770752)).append ((interval770880.append interval771008).append (interval771136.append interval771264)))

end Sic4.Anchor.Replay.GraphTrace
