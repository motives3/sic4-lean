import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 986433 through 987456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval986432 : Range fixed 986432 128 := verified_hot (by decide +kernel)
private theorem interval986560 : Range fixed 986560 128 := verified_hot (by decide +kernel)
private theorem interval986688 : Range fixed 986688 128 := verified_hot (by decide +kernel)
private theorem interval986816 : Range fixed 986816 128 := verified_hot (by decide +kernel)
private theorem interval986944 : Range fixed 986944 128 := verified_hot (by decide +kernel)
private theorem interval987072 : Range fixed 987072 128 := verified_hot (by decide +kernel)
private theorem interval987200 : Range fixed 987200 128 := verified_hot (by decide +kernel)
private theorem interval987328 : Range fixed 987328 128 := verified_hot (by decide +kernel)

theorem page961 : Range fixed 986432 1024 :=
  (((interval986432.append interval986560).append (interval986688.append interval986816)).append ((interval986944.append interval987072).append (interval987200.append interval987328)))

end Sic4.Anchor.Replay.GraphTrace
