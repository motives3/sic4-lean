import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 88385 through 89408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval88384 : Range fixed 88384 128 := verified_hot (by decide +kernel)
private theorem interval88512 : Range fixed 88512 128 := verified_hot (by decide +kernel)
private theorem interval88640 : Range fixed 88640 128 := verified_hot (by decide +kernel)
private theorem interval88768 : Range fixed 88768 128 := verified_hot (by decide +kernel)
private theorem interval88896 : Range fixed 88896 128 := verified_hot (by decide +kernel)
private theorem interval89024 : Range fixed 89024 128 := verified_hot (by decide +kernel)
private theorem interval89152 : Range fixed 89152 128 := verified_hot (by decide +kernel)
private theorem interval89280 : Range fixed 89280 128 := verified_hot (by decide +kernel)

theorem page84 : Range fixed 88384 1024 :=
  (((interval88384.append interval88512).append (interval88640.append interval88768)).append ((interval88896.append interval89024).append (interval89152.append interval89280)))

end Sic4.Anchor.Replay.GraphTrace
