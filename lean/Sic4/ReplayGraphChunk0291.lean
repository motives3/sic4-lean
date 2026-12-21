import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 300353 through 301376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval300352 : Range fixed 300352 128 := verified_hot (by decide +kernel)
private theorem interval300480 : Range fixed 300480 128 := verified_hot (by decide +kernel)
private theorem interval300608 : Range fixed 300608 128 := verified_hot (by decide +kernel)
private theorem interval300736 : Range fixed 300736 128 := verified_hot (by decide +kernel)
private theorem interval300864 : Range fixed 300864 128 := verified_hot (by decide +kernel)
private theorem interval300992 : Range fixed 300992 128 := verified_hot (by decide +kernel)
private theorem interval301120 : Range fixed 301120 128 := verified_hot (by decide +kernel)
private theorem interval301248 : Range fixed 301248 128 := verified_hot (by decide +kernel)

theorem page291 : Range fixed 300352 1024 :=
  (((interval300352.append interval300480).append (interval300608.append interval300736)).append ((interval300864.append interval300992).append (interval301120.append interval301248)))

end Sic4.Anchor.Replay.GraphTrace
