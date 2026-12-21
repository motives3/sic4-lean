import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 904513 through 905536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval904512 : Range fixed 904512 128 := verified_hot (by decide +kernel)
private theorem interval904640 : Range fixed 904640 128 := verified_hot (by decide +kernel)
private theorem interval904768 : Range fixed 904768 128 := verified_hot (by decide +kernel)
private theorem interval904896 : Range fixed 904896 128 := verified_hot (by decide +kernel)
private theorem interval905024 : Range fixed 905024 128 := verified_hot (by decide +kernel)
private theorem interval905152 : Range fixed 905152 128 := verified_hot (by decide +kernel)
private theorem interval905280 : Range fixed 905280 128 := verified_hot (by decide +kernel)
private theorem interval905408 : Range fixed 905408 128 := verified_hot (by decide +kernel)

theorem page881 : Range fixed 904512 1024 :=
  (((interval904512.append interval904640).append (interval904768.append interval904896)).append ((interval905024.append interval905152).append (interval905280.append interval905408)))

end Sic4.Anchor.Replay.GraphTrace
