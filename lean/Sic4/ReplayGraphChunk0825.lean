import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 847169 through 848192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval847168 : Range fixed 847168 128 := verified_hot (by decide +kernel)
private theorem interval847296 : Range fixed 847296 128 := verified_hot (by decide +kernel)
private theorem interval847424 : Range fixed 847424 128 := verified_hot (by decide +kernel)
private theorem interval847552 : Range fixed 847552 128 := verified_hot (by decide +kernel)
private theorem interval847680 : Range fixed 847680 128 := verified_hot (by decide +kernel)
private theorem interval847808 : Range fixed 847808 128 := verified_hot (by decide +kernel)
private theorem interval847936 : Range fixed 847936 128 := verified_hot (by decide +kernel)
private theorem interval848064 : Range fixed 848064 128 := verified_hot (by decide +kernel)

theorem page825 : Range fixed 847168 1024 :=
  (((interval847168.append interval847296).append (interval847424.append interval847552)).append ((interval847680.append interval847808).append (interval847936.append interval848064)))

end Sic4.Anchor.Replay.GraphTrace
