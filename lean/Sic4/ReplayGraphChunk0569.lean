import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 585025 through 586048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval585024 : Range fixed 585024 128 := verified_hot (by decide +kernel)
private theorem interval585152 : Range fixed 585152 128 := verified_hot (by decide +kernel)
private theorem interval585280 : Range fixed 585280 128 := verified_hot (by decide +kernel)
private theorem interval585408 : Range fixed 585408 128 := verified_hot (by decide +kernel)
private theorem interval585536 : Range fixed 585536 128 := verified_hot (by decide +kernel)
private theorem interval585664 : Range fixed 585664 128 := verified_hot (by decide +kernel)
private theorem interval585792 : Range fixed 585792 128 := verified_hot (by decide +kernel)
private theorem interval585920 : Range fixed 585920 128 := verified_hot (by decide +kernel)

theorem page569 : Range fixed 585024 1024 :=
  (((interval585024.append interval585152).append (interval585280.append interval585408)).append ((interval585536.append interval585664).append (interval585792.append interval585920)))

end Sic4.Anchor.Replay.GraphTrace
