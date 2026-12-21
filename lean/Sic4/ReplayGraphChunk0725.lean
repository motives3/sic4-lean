import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 744769 through 745792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval744768 : Range fixed 744768 128 := verified_hot (by decide +kernel)
private theorem interval744896 : Range fixed 744896 128 := verified_hot (by decide +kernel)
private theorem interval745024 : Range fixed 745024 128 := verified_hot (by decide +kernel)
private theorem interval745152 : Range fixed 745152 128 := verified_hot (by decide +kernel)
private theorem interval745280 : Range fixed 745280 128 := verified_hot (by decide +kernel)
private theorem interval745408 : Range fixed 745408 128 := verified_hot (by decide +kernel)
private theorem interval745536 : Range fixed 745536 128 := verified_hot (by decide +kernel)
private theorem interval745664 : Range fixed 745664 128 := verified_hot (by decide +kernel)

theorem page725 : Range fixed 744768 1024 :=
  (((interval744768.append interval744896).append (interval745024.append interval745152)).append ((interval745280.append interval745408).append (interval745536.append interval745664)))

end Sic4.Anchor.Replay.GraphTrace
