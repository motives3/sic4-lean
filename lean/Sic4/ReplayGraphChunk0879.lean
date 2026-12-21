import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 902465 through 903488. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval902464 : Range fixed 902464 128 := verified_hot (by decide +kernel)
private theorem interval902592 : Range fixed 902592 128 := verified_hot (by decide +kernel)
private theorem interval902720 : Range fixed 902720 128 := verified_hot (by decide +kernel)
private theorem interval902848 : Range fixed 902848 128 := verified_hot (by decide +kernel)
private theorem interval902976 : Range fixed 902976 128 := verified_hot (by decide +kernel)
private theorem interval903104 : Range fixed 903104 128 := verified_hot (by decide +kernel)
private theorem interval903232 : Range fixed 903232 128 := verified_hot (by decide +kernel)
private theorem interval903360 : Range fixed 903360 128 := verified_hot (by decide +kernel)

theorem page879 : Range fixed 902464 1024 :=
  (((interval902464.append interval902592).append (interval902720.append interval902848)).append ((interval902976.append interval903104).append (interval903232.append interval903360)))

end Sic4.Anchor.Replay.GraphTrace
