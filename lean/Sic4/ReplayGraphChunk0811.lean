import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 832833 through 833856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval832832 : Range fixed 832832 128 := verified_hot (by decide +kernel)
private theorem interval832960 : Range fixed 832960 128 := verified_hot (by decide +kernel)
private theorem interval833088 : Range fixed 833088 128 := verified_hot (by decide +kernel)
private theorem interval833216 : Range fixed 833216 128 := verified_hot (by decide +kernel)
private theorem interval833344 : Range fixed 833344 128 := verified_hot (by decide +kernel)
private theorem interval833472 : Range fixed 833472 128 := verified_hot (by decide +kernel)
private theorem interval833600 : Range fixed 833600 128 := verified_hot (by decide +kernel)
private theorem interval833728 : Range fixed 833728 128 := verified_hot (by decide +kernel)

theorem page811 : Range fixed 832832 1024 :=
  (((interval832832.append interval832960).append (interval833088.append interval833216)).append ((interval833344.append interval833472).append (interval833600.append interval833728)))

end Sic4.Anchor.Replay.GraphTrace
