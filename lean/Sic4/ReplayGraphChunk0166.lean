import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 172353 through 173376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval172352 : Range fixed 172352 128 := verified_hot (by decide +kernel)
private theorem interval172480 : Range fixed 172480 128 := verified_hot (by decide +kernel)
private theorem interval172608 : Range fixed 172608 128 := verified_hot (by decide +kernel)
private theorem interval172736 : Range fixed 172736 128 := verified_hot (by decide +kernel)
private theorem interval172864 : Range fixed 172864 128 := verified_hot (by decide +kernel)
private theorem interval172992 : Range fixed 172992 128 := verified_hot (by decide +kernel)
private theorem interval173120 : Range fixed 173120 128 := verified_hot (by decide +kernel)
private theorem interval173248 : Range fixed 173248 128 := verified_hot (by decide +kernel)

theorem page166 : Range fixed 172352 1024 :=
  (((interval172352.append interval172480).append (interval172608.append interval172736)).append ((interval172864.append interval172992).append (interval173120.append interval173248)))

end Sic4.Anchor.Replay.GraphTrace
