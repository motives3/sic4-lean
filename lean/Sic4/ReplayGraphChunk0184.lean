import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 190785 through 191808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval190784 : Range fixed 190784 128 := verified_hot (by decide +kernel)
private theorem interval190912 : Range fixed 190912 128 := verified_hot (by decide +kernel)
private theorem interval191040 : Range fixed 191040 128 := verified_hot (by decide +kernel)
private theorem interval191168 : Range fixed 191168 128 := verified_hot (by decide +kernel)
private theorem interval191296 : Range fixed 191296 128 := verified_hot (by decide +kernel)
private theorem interval191424 : Range fixed 191424 128 := verified_hot (by decide +kernel)
private theorem interval191552 : Range fixed 191552 128 := verified_hot (by decide +kernel)
private theorem interval191680 : Range fixed 191680 128 := verified_hot (by decide +kernel)

theorem page184 : Range fixed 190784 1024 :=
  (((interval190784.append interval190912).append (interval191040.append interval191168)).append ((interval191296.append interval191424).append (interval191552.append interval191680)))

end Sic4.Anchor.Replay.GraphTrace
