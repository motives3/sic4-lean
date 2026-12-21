import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 9537 through 10560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval9536 : Range fixed 9536 128 := verified_hot (by decide +kernel)
private theorem interval9664 : Range fixed 9664 128 := verified_hot (by decide +kernel)
private theorem interval9792 : Range fixed 9792 128 := verified_hot (by decide +kernel)
private theorem interval9920 : Range fixed 9920 128 := verified_hot (by decide +kernel)
private theorem interval10048 : Range fixed 10048 128 := verified_hot (by decide +kernel)
private theorem interval10176 : Range fixed 10176 128 := verified_hot (by decide +kernel)
private theorem interval10304 : Range fixed 10304 128 := verified_hot (by decide +kernel)
private theorem interval10432 : Range fixed 10432 128 := verified_hot (by decide +kernel)

theorem page7 : Range fixed 9536 1024 :=
  (((interval9536.append interval9664).append (interval9792.append interval9920)).append ((interval10048.append interval10176).append (interval10304.append interval10432)))

end Sic4.Anchor.Replay.GraphTrace
