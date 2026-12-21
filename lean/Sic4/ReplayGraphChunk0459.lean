import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 472385 through 473408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval472384 : Range fixed 472384 128 := verified_hot (by decide +kernel)
private theorem interval472512 : Range fixed 472512 128 := verified_hot (by decide +kernel)
private theorem interval472640 : Range fixed 472640 128 := verified_hot (by decide +kernel)
private theorem interval472768 : Range fixed 472768 128 := verified_hot (by decide +kernel)
private theorem interval472896 : Range fixed 472896 128 := verified_hot (by decide +kernel)
private theorem interval473024 : Range fixed 473024 128 := verified_hot (by decide +kernel)
private theorem interval473152 : Range fixed 473152 128 := verified_hot (by decide +kernel)
private theorem interval473280 : Range fixed 473280 128 := verified_hot (by decide +kernel)

theorem page459 : Range fixed 472384 1024 :=
  (((interval472384.append interval472512).append (interval472640.append interval472768)).append ((interval472896.append interval473024).append (interval473152.append interval473280)))

end Sic4.Anchor.Replay.GraphTrace
