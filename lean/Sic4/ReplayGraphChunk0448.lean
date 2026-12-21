import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 461121 through 462144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval461120 : Range fixed 461120 128 := verified_hot (by decide +kernel)
private theorem interval461248 : Range fixed 461248 128 := verified_hot (by decide +kernel)
private theorem interval461376 : Range fixed 461376 128 := verified_hot (by decide +kernel)
private theorem interval461504 : Range fixed 461504 128 := verified_hot (by decide +kernel)
private theorem interval461632 : Range fixed 461632 128 := verified_hot (by decide +kernel)
private theorem interval461760 : Range fixed 461760 128 := verified_hot (by decide +kernel)
private theorem interval461888 : Range fixed 461888 128 := verified_hot (by decide +kernel)
private theorem interval462016 : Range fixed 462016 128 := verified_hot (by decide +kernel)

theorem page448 : Range fixed 461120 1024 :=
  (((interval461120.append interval461248).append (interval461376.append interval461504)).append ((interval461632.append interval461760).append (interval461888.append interval462016)))

end Sic4.Anchor.Replay.GraphTrace
