import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 758081 through 759104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval758080 : Range fixed 758080 128 := verified_hot (by decide +kernel)
private theorem interval758208 : Range fixed 758208 128 := verified_hot (by decide +kernel)
private theorem interval758336 : Range fixed 758336 128 := verified_hot (by decide +kernel)
private theorem interval758464 : Range fixed 758464 128 := verified_hot (by decide +kernel)
private theorem interval758592 : Range fixed 758592 128 := verified_hot (by decide +kernel)
private theorem interval758720 : Range fixed 758720 128 := verified_hot (by decide +kernel)
private theorem interval758848 : Range fixed 758848 128 := verified_hot (by decide +kernel)
private theorem interval758976 : Range fixed 758976 128 := verified_hot (by decide +kernel)

theorem page738 : Range fixed 758080 1024 :=
  (((interval758080.append interval758208).append (interval758336.append interval758464)).append ((interval758592.append interval758720).append (interval758848.append interval758976)))

end Sic4.Anchor.Replay.GraphTrace
