import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 783681 through 784704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval783680 : Range fixed 783680 128 := verified_hot (by decide +kernel)
private theorem interval783808 : Range fixed 783808 128 := verified_hot (by decide +kernel)
private theorem interval783936 : Range fixed 783936 128 := verified_hot (by decide +kernel)
private theorem interval784064 : Range fixed 784064 128 := verified_hot (by decide +kernel)
private theorem interval784192 : Range fixed 784192 128 := verified_hot (by decide +kernel)
private theorem interval784320 : Range fixed 784320 128 := verified_hot (by decide +kernel)
private theorem interval784448 : Range fixed 784448 128 := verified_hot (by decide +kernel)
private theorem interval784576 : Range fixed 784576 128 := verified_hot (by decide +kernel)

theorem page763 : Range fixed 783680 1024 :=
  (((interval783680.append interval783808).append (interval783936.append interval784064)).append ((interval784192.append interval784320).append (interval784448.append interval784576)))

end Sic4.Anchor.Replay.GraphTrace
