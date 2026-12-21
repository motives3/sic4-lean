import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 303425 through 304448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval303424 : Range fixed 303424 128 := verified_hot (by decide +kernel)
private theorem interval303552 : Range fixed 303552 128 := verified_hot (by decide +kernel)
private theorem interval303680 : Range fixed 303680 128 := verified_hot (by decide +kernel)
private theorem interval303808 : Range fixed 303808 128 := verified_hot (by decide +kernel)
private theorem interval303936 : Range fixed 303936 128 := verified_hot (by decide +kernel)
private theorem interval304064 : Range fixed 304064 128 := verified_hot (by decide +kernel)
private theorem interval304192 : Range fixed 304192 128 := verified_hot (by decide +kernel)
private theorem interval304320 : Range fixed 304320 128 := verified_hot (by decide +kernel)

theorem page294 : Range fixed 303424 1024 :=
  (((interval303424.append interval303552).append (interval303680.append interval303808)).append ((interval303936.append interval304064).append (interval304192.append interval304320)))

end Sic4.Anchor.Replay.GraphTrace
