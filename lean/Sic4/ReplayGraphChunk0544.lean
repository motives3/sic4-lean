import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 559425 through 560448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval559424 : Range fixed 559424 128 := verified_hot (by decide +kernel)
private theorem interval559552 : Range fixed 559552 128 := verified_hot (by decide +kernel)
private theorem interval559680 : Range fixed 559680 128 := verified_hot (by decide +kernel)
private theorem interval559808 : Range fixed 559808 128 := verified_hot (by decide +kernel)
private theorem interval559936 : Range fixed 559936 128 := verified_hot (by decide +kernel)
private theorem interval560064 : Range fixed 560064 128 := verified_hot (by decide +kernel)
private theorem interval560192 : Range fixed 560192 128 := verified_hot (by decide +kernel)
private theorem interval560320 : Range fixed 560320 128 := verified_hot (by decide +kernel)

theorem page544 : Range fixed 559424 1024 :=
  (((interval559424.append interval559552).append (interval559680.append interval559808)).append ((interval559936.append interval560064).append (interval560192.append interval560320)))

end Sic4.Anchor.Replay.GraphTrace
