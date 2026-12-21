import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 913729 through 914752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval913728 : Range fixed 913728 128 := verified_hot (by decide +kernel)
private theorem interval913856 : Range fixed 913856 128 := verified_hot (by decide +kernel)
private theorem interval913984 : Range fixed 913984 128 := verified_hot (by decide +kernel)
private theorem interval914112 : Range fixed 914112 128 := verified_hot (by decide +kernel)
private theorem interval914240 : Range fixed 914240 128 := verified_hot (by decide +kernel)
private theorem interval914368 : Range fixed 914368 128 := verified_hot (by decide +kernel)
private theorem interval914496 : Range fixed 914496 128 := verified_hot (by decide +kernel)
private theorem interval914624 : Range fixed 914624 128 := verified_hot (by decide +kernel)

theorem page890 : Range fixed 913728 1024 :=
  (((interval913728.append interval913856).append (interval913984.append interval914112)).append ((interval914240.append interval914368).append (interval914496.append interval914624)))

end Sic4.Anchor.Replay.GraphTrace
