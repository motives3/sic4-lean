import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 385345 through 386368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval385344 : Range fixed 385344 128 := verified_hot (by decide +kernel)
private theorem interval385472 : Range fixed 385472 128 := verified_hot (by decide +kernel)
private theorem interval385600 : Range fixed 385600 128 := verified_hot (by decide +kernel)
private theorem interval385728 : Range fixed 385728 128 := verified_hot (by decide +kernel)
private theorem interval385856 : Range fixed 385856 128 := verified_hot (by decide +kernel)
private theorem interval385984 : Range fixed 385984 128 := verified_hot (by decide +kernel)
private theorem interval386112 : Range fixed 386112 128 := verified_hot (by decide +kernel)
private theorem interval386240 : Range fixed 386240 128 := verified_hot (by decide +kernel)

theorem page374 : Range fixed 385344 1024 :=
  (((interval385344.append interval385472).append (interval385600.append interval385728)).append ((interval385856.append interval385984).append (interval386112.append interval386240)))

end Sic4.Anchor.Replay.GraphTrace
