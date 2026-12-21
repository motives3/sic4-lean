import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 125249 through 126272. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval125248 : Range fixed 125248 128 := verified_hot (by decide +kernel)
private theorem interval125376 : Range fixed 125376 128 := verified_hot (by decide +kernel)
private theorem interval125504 : Range fixed 125504 128 := verified_hot (by decide +kernel)
private theorem interval125632 : Range fixed 125632 128 := verified_hot (by decide +kernel)
private theorem interval125760 : Range fixed 125760 128 := verified_hot (by decide +kernel)
private theorem interval125888 : Range fixed 125888 128 := verified_hot (by decide +kernel)
private theorem interval126016 : Range fixed 126016 128 := verified_hot (by decide +kernel)
private theorem interval126144 : Range fixed 126144 128 := verified_hot (by decide +kernel)

theorem page120 : Range fixed 125248 1024 :=
  (((interval125248.append interval125376).append (interval125504.append interval125632)).append ((interval125760.append interval125888).append (interval126016.append interval126144)))

end Sic4.Anchor.Replay.GraphTrace
