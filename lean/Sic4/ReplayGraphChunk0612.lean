import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 629057 through 630080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval629056 : Range fixed 629056 128 := verified_hot (by decide +kernel)
private theorem interval629184 : Range fixed 629184 128 := verified_hot (by decide +kernel)
private theorem interval629312 : Range fixed 629312 128 := verified_hot (by decide +kernel)
private theorem interval629440 : Range fixed 629440 128 := verified_hot (by decide +kernel)
private theorem interval629568 : Range fixed 629568 128 := verified_hot (by decide +kernel)
private theorem interval629696 : Range fixed 629696 128 := verified_hot (by decide +kernel)
private theorem interval629824 : Range fixed 629824 128 := verified_hot (by decide +kernel)
private theorem interval629952 : Range fixed 629952 128 := verified_hot (by decide +kernel)

theorem page612 : Range fixed 629056 1024 :=
  (((interval629056.append interval629184).append (interval629312.append interval629440)).append ((interval629568.append interval629696).append (interval629824.append interval629952)))

end Sic4.Anchor.Replay.GraphTrace
