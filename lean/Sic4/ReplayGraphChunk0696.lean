import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 715073 through 716096. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval715072 : Range fixed 715072 128 := verified_hot (by decide +kernel)
private theorem interval715200 : Range fixed 715200 128 := verified_hot (by decide +kernel)
private theorem interval715328 : Range fixed 715328 128 := verified_hot (by decide +kernel)
private theorem interval715456 : Range fixed 715456 128 := verified_hot (by decide +kernel)
private theorem interval715584 : Range fixed 715584 128 := verified_hot (by decide +kernel)
private theorem interval715712 : Range fixed 715712 128 := verified_hot (by decide +kernel)
private theorem interval715840 : Range fixed 715840 128 := verified_hot (by decide +kernel)
private theorem interval715968 : Range fixed 715968 128 := verified_hot (by decide +kernel)

theorem page696 : Range fixed 715072 1024 :=
  (((interval715072.append interval715200).append (interval715328.append interval715456)).append ((interval715584.append interval715712).append (interval715840.append interval715968)))

end Sic4.Anchor.Replay.GraphTrace
