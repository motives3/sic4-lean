import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 59713 through 60736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval59712 : Range fixed 59712 128 := verified_hot (by decide +kernel)
private theorem interval59840 : Range fixed 59840 128 := verified_hot (by decide +kernel)
private theorem interval59968 : Range fixed 59968 128 := verified_hot (by decide +kernel)
private theorem interval60096 : Range fixed 60096 128 := verified_hot (by decide +kernel)
private theorem interval60224 : Range fixed 60224 128 := verified_hot (by decide +kernel)
private theorem interval60352 : Range fixed 60352 128 := verified_hot (by decide +kernel)
private theorem interval60480 : Range fixed 60480 128 := verified_hot (by decide +kernel)
private theorem interval60608 : Range fixed 60608 128 := verified_hot (by decide +kernel)

theorem page56 : Range fixed 59712 1024 :=
  (((interval59712.append interval59840).append (interval59968.append interval60096)).append ((interval60224.append interval60352).append (interval60480.append interval60608)))

end Sic4.Anchor.Replay.GraphTrace
