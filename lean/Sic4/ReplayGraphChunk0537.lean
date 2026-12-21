import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 552257 through 553280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval552256 : Range fixed 552256 128 := verified_hot (by decide +kernel)
private theorem interval552384 : Range fixed 552384 128 := verified_hot (by decide +kernel)
private theorem interval552512 : Range fixed 552512 128 := verified_hot (by decide +kernel)
private theorem interval552640 : Range fixed 552640 128 := verified_hot (by decide +kernel)
private theorem interval552768 : Range fixed 552768 128 := verified_hot (by decide +kernel)
private theorem interval552896 : Range fixed 552896 128 := verified_hot (by decide +kernel)
private theorem interval553024 : Range fixed 553024 128 := verified_hot (by decide +kernel)
private theorem interval553152 : Range fixed 553152 128 := verified_hot (by decide +kernel)

theorem page537 : Range fixed 552256 1024 :=
  (((interval552256.append interval552384).append (interval552512.append interval552640)).append ((interval552768.append interval552896).append (interval553024.append interval553152)))

end Sic4.Anchor.Replay.GraphTrace
