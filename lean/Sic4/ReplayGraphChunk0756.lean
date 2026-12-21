import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 776513 through 777536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval776512 : Range fixed 776512 128 := verified_hot (by decide +kernel)
private theorem interval776640 : Range fixed 776640 128 := verified_hot (by decide +kernel)
private theorem interval776768 : Range fixed 776768 128 := verified_hot (by decide +kernel)
private theorem interval776896 : Range fixed 776896 128 := verified_hot (by decide +kernel)
private theorem interval777024 : Range fixed 777024 128 := verified_hot (by decide +kernel)
private theorem interval777152 : Range fixed 777152 128 := verified_hot (by decide +kernel)
private theorem interval777280 : Range fixed 777280 128 := verified_hot (by decide +kernel)
private theorem interval777408 : Range fixed 777408 128 := verified_hot (by decide +kernel)

theorem page756 : Range fixed 776512 1024 :=
  (((interval776512.append interval776640).append (interval776768.append interval776896)).append ((interval777024.append interval777152).append (interval777280.append interval777408)))

end Sic4.Anchor.Replay.GraphTrace
