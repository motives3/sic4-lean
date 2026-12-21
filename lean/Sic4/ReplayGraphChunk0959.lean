import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 984385 through 985408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval984384 : Range fixed 984384 128 := verified_hot (by decide +kernel)
private theorem interval984512 : Range fixed 984512 128 := verified_hot (by decide +kernel)
private theorem interval984640 : Range fixed 984640 128 := verified_hot (by decide +kernel)
private theorem interval984768 : Range fixed 984768 128 := verified_hot (by decide +kernel)
private theorem interval984896 : Range fixed 984896 128 := verified_hot (by decide +kernel)
private theorem interval985024 : Range fixed 985024 128 := verified_hot (by decide +kernel)
private theorem interval985152 : Range fixed 985152 128 := verified_hot (by decide +kernel)
private theorem interval985280 : Range fixed 985280 128 := verified_hot (by decide +kernel)

theorem page959 : Range fixed 984384 1024 :=
  (((interval984384.append interval984512).append (interval984640.append interval984768)).append ((interval984896.append interval985024).append (interval985152.append interval985280)))

end Sic4.Anchor.Replay.GraphTrace
