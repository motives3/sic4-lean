import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 777537 through 778560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval777536 : Range fixed 777536 128 := verified_hot (by decide +kernel)
private theorem interval777664 : Range fixed 777664 128 := verified_hot (by decide +kernel)
private theorem interval777792 : Range fixed 777792 128 := verified_hot (by decide +kernel)
private theorem interval777920 : Range fixed 777920 128 := verified_hot (by decide +kernel)
private theorem interval778048 : Range fixed 778048 128 := verified_hot (by decide +kernel)
private theorem interval778176 : Range fixed 778176 128 := verified_hot (by decide +kernel)
private theorem interval778304 : Range fixed 778304 128 := verified_hot (by decide +kernel)
private theorem interval778432 : Range fixed 778432 128 := verified_hot (by decide +kernel)

theorem page757 : Range fixed 777536 1024 :=
  (((interval777536.append interval777664).append (interval777792.append interval777920)).append ((interval778048.append interval778176).append (interval778304.append interval778432)))

end Sic4.Anchor.Replay.GraphTrace
