import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 201025 through 202048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval201024 : Range fixed 201024 128 := verified_hot (by decide +kernel)
private theorem interval201152 : Range fixed 201152 128 := verified_hot (by decide +kernel)
private theorem interval201280 : Range fixed 201280 128 := verified_hot (by decide +kernel)
private theorem interval201408 : Range fixed 201408 128 := verified_hot (by decide +kernel)
private theorem interval201536 : Range fixed 201536 128 := verified_hot (by decide +kernel)
private theorem interval201664 : Range fixed 201664 128 := verified_hot (by decide +kernel)
private theorem interval201792 : Range fixed 201792 128 := verified_hot (by decide +kernel)
private theorem interval201920 : Range fixed 201920 128 := verified_hot (by decide +kernel)

theorem page194 : Range fixed 201024 1024 :=
  (((interval201024.append interval201152).append (interval201280.append interval201408)).append ((interval201536.append interval201664).append (interval201792.append interval201920)))

end Sic4.Anchor.Replay.GraphTrace
