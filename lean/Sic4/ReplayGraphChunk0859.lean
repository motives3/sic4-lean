import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 881985 through 883008. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval881984 : Range fixed 881984 128 := verified_hot (by decide +kernel)
private theorem interval882112 : Range fixed 882112 128 := verified_hot (by decide +kernel)
private theorem interval882240 : Range fixed 882240 128 := verified_hot (by decide +kernel)
private theorem interval882368 : Range fixed 882368 128 := verified_hot (by decide +kernel)
private theorem interval882496 : Range fixed 882496 128 := verified_hot (by decide +kernel)
private theorem interval882624 : Range fixed 882624 128 := verified_hot (by decide +kernel)
private theorem interval882752 : Range fixed 882752 128 := verified_hot (by decide +kernel)
private theorem interval882880 : Range fixed 882880 128 := verified_hot (by decide +kernel)

theorem page859 : Range fixed 881984 1024 :=
  (((interval881984.append interval882112).append (interval882240.append interval882368)).append ((interval882496.append interval882624).append (interval882752.append interval882880)))

end Sic4.Anchor.Replay.GraphTrace
