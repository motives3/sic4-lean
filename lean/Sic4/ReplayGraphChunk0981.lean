import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1006913 through 1007936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1006912 : Range fixed 1006912 128 := verified_hot (by decide +kernel)
private theorem interval1007040 : Range fixed 1007040 128 := verified_hot (by decide +kernel)
private theorem interval1007168 : Range fixed 1007168 128 := verified_hot (by decide +kernel)
private theorem interval1007296 : Range fixed 1007296 128 := verified_hot (by decide +kernel)
private theorem interval1007424 : Range fixed 1007424 128 := verified_hot (by decide +kernel)
private theorem interval1007552 : Range fixed 1007552 128 := verified_hot (by decide +kernel)
private theorem interval1007680 : Range fixed 1007680 128 := verified_hot (by decide +kernel)
private theorem interval1007808 : Range fixed 1007808 128 := verified_hot (by decide +kernel)

theorem page981 : Range fixed 1006912 1024 :=
  (((interval1006912.append interval1007040).append (interval1007168.append interval1007296)).append ((interval1007424.append interval1007552).append (interval1007680.append interval1007808)))

end Sic4.Anchor.Replay.GraphTrace
