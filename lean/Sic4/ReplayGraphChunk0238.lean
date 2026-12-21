import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 246081 through 247104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval246080 : Range fixed 246080 128 := verified_hot (by decide +kernel)
private theorem interval246208 : Range fixed 246208 128 := verified_hot (by decide +kernel)
private theorem interval246336 : Range fixed 246336 128 := verified_hot (by decide +kernel)
private theorem interval246464 : Range fixed 246464 128 := verified_hot (by decide +kernel)
private theorem interval246592 : Range fixed 246592 128 := verified_hot (by decide +kernel)
private theorem interval246720 : Range fixed 246720 128 := verified_hot (by decide +kernel)
private theorem interval246848 : Range fixed 246848 128 := verified_hot (by decide +kernel)
private theorem interval246976 : Range fixed 246976 128 := verified_hot (by decide +kernel)

theorem page238 : Range fixed 246080 1024 :=
  (((interval246080.append interval246208).append (interval246336.append interval246464)).append ((interval246592.append interval246720).append (interval246848.append interval246976)))

end Sic4.Anchor.Replay.GraphTrace
