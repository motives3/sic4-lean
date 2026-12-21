import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 955713 through 956736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval955712 : Range fixed 955712 128 := verified_hot (by decide +kernel)
private theorem interval955840 : Range fixed 955840 128 := verified_hot (by decide +kernel)
private theorem interval955968 : Range fixed 955968 128 := verified_hot (by decide +kernel)
private theorem interval956096 : Range fixed 956096 128 := verified_hot (by decide +kernel)
private theorem interval956224 : Range fixed 956224 128 := verified_hot (by decide +kernel)
private theorem interval956352 : Range fixed 956352 128 := verified_hot (by decide +kernel)
private theorem interval956480 : Range fixed 956480 128 := verified_hot (by decide +kernel)
private theorem interval956608 : Range fixed 956608 128 := verified_hot (by decide +kernel)

theorem page931 : Range fixed 955712 1024 :=
  (((interval955712.append interval955840).append (interval955968.append interval956096)).append ((interval956224.append interval956352).append (interval956480.append interval956608)))

end Sic4.Anchor.Replay.GraphTrace
