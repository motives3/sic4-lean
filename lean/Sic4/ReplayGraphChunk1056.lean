import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1083713 through 1084736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1083712 : Range fixed 1083712 128 := verified_hot (by decide +kernel)
private theorem interval1083840 : Range fixed 1083840 128 := verified_hot (by decide +kernel)
private theorem interval1083968 : Range fixed 1083968 128 := verified_hot (by decide +kernel)
private theorem interval1084096 : Range fixed 1084096 128 := verified_hot (by decide +kernel)
private theorem interval1084224 : Range fixed 1084224 128 := verified_hot (by decide +kernel)
private theorem interval1084352 : Range fixed 1084352 128 := verified_hot (by decide +kernel)
private theorem interval1084480 : Range fixed 1084480 128 := verified_hot (by decide +kernel)
private theorem interval1084608 : Range fixed 1084608 128 := verified_hot (by decide +kernel)

theorem page1056 : Range fixed 1083712 1024 :=
  (((interval1083712.append interval1083840).append (interval1083968.append interval1084096)).append ((interval1084224.append interval1084352).append (interval1084480.append interval1084608)))

end Sic4.Anchor.Replay.GraphTrace
