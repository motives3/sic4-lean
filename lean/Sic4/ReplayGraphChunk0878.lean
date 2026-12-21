import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 901441 through 902464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval901440 : Range fixed 901440 128 := verified_hot (by decide +kernel)
private theorem interval901568 : Range fixed 901568 128 := verified_hot (by decide +kernel)
private theorem interval901696 : Range fixed 901696 128 := verified_hot (by decide +kernel)
private theorem interval901824 : Range fixed 901824 128 := verified_hot (by decide +kernel)
private theorem interval901952 : Range fixed 901952 128 := verified_hot (by decide +kernel)
private theorem interval902080 : Range fixed 902080 128 := verified_hot (by decide +kernel)
private theorem interval902208 : Range fixed 902208 128 := verified_hot (by decide +kernel)
private theorem interval902336 : Range fixed 902336 128 := verified_hot (by decide +kernel)

theorem page878 : Range fixed 901440 1024 :=
  (((interval901440.append interval901568).append (interval901696.append interval901824)).append ((interval901952.append interval902080).append (interval902208.append interval902336)))

end Sic4.Anchor.Replay.GraphTrace
