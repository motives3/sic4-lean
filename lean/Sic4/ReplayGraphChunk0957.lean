import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 982337 through 983360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval982336 : Range fixed 982336 128 := verified_hot (by decide +kernel)
private theorem interval982464 : Range fixed 982464 128 := verified_hot (by decide +kernel)
private theorem interval982592 : Range fixed 982592 128 := verified_hot (by decide +kernel)
private theorem interval982720 : Range fixed 982720 128 := verified_hot (by decide +kernel)
private theorem interval982848 : Range fixed 982848 128 := verified_hot (by decide +kernel)
private theorem interval982976 : Range fixed 982976 128 := verified_hot (by decide +kernel)
private theorem interval983104 : Range fixed 983104 128 := verified_hot (by decide +kernel)
private theorem interval983232 : Range fixed 983232 128 := verified_hot (by decide +kernel)

theorem page957 : Range fixed 982336 1024 :=
  (((interval982336.append interval982464).append (interval982592.append interval982720)).append ((interval982848.append interval982976).append (interval983104.append interval983232)))

end Sic4.Anchor.Replay.GraphTrace
