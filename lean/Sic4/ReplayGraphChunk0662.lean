import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 680257 through 681280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval680256 : Range fixed 680256 128 := verified_hot (by decide +kernel)
private theorem interval680384 : Range fixed 680384 128 := verified_hot (by decide +kernel)
private theorem interval680512 : Range fixed 680512 128 := verified_hot (by decide +kernel)
private theorem interval680640 : Range fixed 680640 128 := verified_hot (by decide +kernel)
private theorem interval680768 : Range fixed 680768 128 := verified_hot (by decide +kernel)
private theorem interval680896 : Range fixed 680896 128 := verified_hot (by decide +kernel)
private theorem interval681024 : Range fixed 681024 128 := verified_hot (by decide +kernel)
private theorem interval681152 : Range fixed 681152 128 := verified_hot (by decide +kernel)

theorem page662 : Range fixed 680256 1024 :=
  (((interval680256.append interval680384).append (interval680512.append interval680640)).append ((interval680768.append interval680896).append (interval681024.append interval681152)))

end Sic4.Anchor.Replay.GraphTrace
