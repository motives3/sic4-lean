import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 104769 through 105792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval104768 : Range fixed 104768 128 := verified_hot (by decide +kernel)
private theorem interval104896 : Range fixed 104896 128 := verified_hot (by decide +kernel)
private theorem interval105024 : Range fixed 105024 128 := verified_hot (by decide +kernel)
private theorem interval105152 : Range fixed 105152 128 := verified_hot (by decide +kernel)
private theorem interval105280 : Range fixed 105280 128 := verified_hot (by decide +kernel)
private theorem interval105408 : Range fixed 105408 128 := verified_hot (by decide +kernel)
private theorem interval105536 : Range fixed 105536 128 := verified_hot (by decide +kernel)
private theorem interval105664 : Range fixed 105664 128 := verified_hot (by decide +kernel)

theorem page100 : Range fixed 104768 1024 :=
  (((interval104768.append interval104896).append (interval105024.append interval105152)).append ((interval105280.append interval105408).append (interval105536.append interval105664)))

end Sic4.Anchor.Replay.GraphTrace
