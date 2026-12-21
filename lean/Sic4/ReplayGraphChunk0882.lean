import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 905537 through 906560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval905536 : Range fixed 905536 128 := verified_hot (by decide +kernel)
private theorem interval905664 : Range fixed 905664 128 := verified_hot (by decide +kernel)
private theorem interval905792 : Range fixed 905792 128 := verified_hot (by decide +kernel)
private theorem interval905920 : Range fixed 905920 128 := verified_hot (by decide +kernel)
private theorem interval906048 : Range fixed 906048 128 := verified_hot (by decide +kernel)
private theorem interval906176 : Range fixed 906176 128 := verified_hot (by decide +kernel)
private theorem interval906304 : Range fixed 906304 128 := verified_hot (by decide +kernel)
private theorem interval906432 : Range fixed 906432 128 := verified_hot (by decide +kernel)

theorem page882 : Range fixed 905536 1024 :=
  (((interval905536.append interval905664).append (interval905792.append interval905920)).append ((interval906048.append interval906176).append (interval906304.append interval906432)))

end Sic4.Anchor.Replay.GraphTrace
