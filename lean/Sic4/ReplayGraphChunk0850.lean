import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 872769 through 873792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval872768 : Range fixed 872768 128 := verified_hot (by decide +kernel)
private theorem interval872896 : Range fixed 872896 128 := verified_hot (by decide +kernel)
private theorem interval873024 : Range fixed 873024 128 := verified_hot (by decide +kernel)
private theorem interval873152 : Range fixed 873152 128 := verified_hot (by decide +kernel)
private theorem interval873280 : Range fixed 873280 128 := verified_hot (by decide +kernel)
private theorem interval873408 : Range fixed 873408 128 := verified_hot (by decide +kernel)
private theorem interval873536 : Range fixed 873536 128 := verified_hot (by decide +kernel)
private theorem interval873664 : Range fixed 873664 128 := verified_hot (by decide +kernel)

theorem page850 : Range fixed 872768 1024 :=
  (((interval872768.append interval872896).append (interval873024.append interval873152)).append ((interval873280.append interval873408).append (interval873536.append interval873664)))

end Sic4.Anchor.Replay.GraphTrace
