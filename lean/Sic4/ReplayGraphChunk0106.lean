import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 110913 through 111936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval110912 : Range fixed 110912 128 := verified_hot (by decide +kernel)
private theorem interval111040 : Range fixed 111040 128 := verified_hot (by decide +kernel)
private theorem interval111168 : Range fixed 111168 128 := verified_hot (by decide +kernel)
private theorem interval111296 : Range fixed 111296 128 := verified_hot (by decide +kernel)
private theorem interval111424 : Range fixed 111424 128 := verified_hot (by decide +kernel)
private theorem interval111552 : Range fixed 111552 128 := verified_hot (by decide +kernel)
private theorem interval111680 : Range fixed 111680 128 := verified_hot (by decide +kernel)
private theorem interval111808 : Range fixed 111808 128 := verified_hot (by decide +kernel)

theorem page106 : Range fixed 110912 1024 :=
  (((interval110912.append interval111040).append (interval111168.append interval111296)).append ((interval111424.append interval111552).append (interval111680.append interval111808)))

end Sic4.Anchor.Replay.GraphTrace
