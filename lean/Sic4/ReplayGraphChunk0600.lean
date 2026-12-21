import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 616769 through 617792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval616768 : Range fixed 616768 128 := verified_hot (by decide +kernel)
private theorem interval616896 : Range fixed 616896 128 := verified_hot (by decide +kernel)
private theorem interval617024 : Range fixed 617024 128 := verified_hot (by decide +kernel)
private theorem interval617152 : Range fixed 617152 128 := verified_hot (by decide +kernel)
private theorem interval617280 : Range fixed 617280 128 := verified_hot (by decide +kernel)
private theorem interval617408 : Range fixed 617408 128 := verified_hot (by decide +kernel)
private theorem interval617536 : Range fixed 617536 128 := verified_hot (by decide +kernel)
private theorem interval617664 : Range fixed 617664 128 := verified_hot (by decide +kernel)

theorem page600 : Range fixed 616768 1024 :=
  (((interval616768.append interval616896).append (interval617024.append interval617152)).append ((interval617280.append interval617408).append (interval617536.append interval617664)))

end Sic4.Anchor.Replay.GraphTrace
