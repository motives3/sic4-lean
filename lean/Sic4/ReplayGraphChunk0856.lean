import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 878913 through 879936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval878912 : Range fixed 878912 128 := verified_hot (by decide +kernel)
private theorem interval879040 : Range fixed 879040 128 := verified_hot (by decide +kernel)
private theorem interval879168 : Range fixed 879168 128 := verified_hot (by decide +kernel)
private theorem interval879296 : Range fixed 879296 128 := verified_hot (by decide +kernel)
private theorem interval879424 : Range fixed 879424 128 := verified_hot (by decide +kernel)
private theorem interval879552 : Range fixed 879552 128 := verified_hot (by decide +kernel)
private theorem interval879680 : Range fixed 879680 128 := verified_hot (by decide +kernel)
private theorem interval879808 : Range fixed 879808 128 := verified_hot (by decide +kernel)

theorem page856 : Range fixed 878912 1024 :=
  (((interval878912.append interval879040).append (interval879168.append interval879296)).append ((interval879424.append interval879552).append (interval879680.append interval879808)))

end Sic4.Anchor.Replay.GraphTrace
