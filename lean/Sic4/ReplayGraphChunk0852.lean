import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 874817 through 875840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval874816 : Range fixed 874816 128 := verified_hot (by decide +kernel)
private theorem interval874944 : Range fixed 874944 128 := verified_hot (by decide +kernel)
private theorem interval875072 : Range fixed 875072 128 := verified_hot (by decide +kernel)
private theorem interval875200 : Range fixed 875200 128 := verified_hot (by decide +kernel)
private theorem interval875328 : Range fixed 875328 128 := verified_hot (by decide +kernel)
private theorem interval875456 : Range fixed 875456 128 := verified_hot (by decide +kernel)
private theorem interval875584 : Range fixed 875584 128 := verified_hot (by decide +kernel)
private theorem interval875712 : Range fixed 875712 128 := verified_hot (by decide +kernel)

theorem page852 : Range fixed 874816 1024 :=
  (((interval874816.append interval874944).append (interval875072.append interval875200)).append ((interval875328.append interval875456).append (interval875584.append interval875712)))

end Sic4.Anchor.Replay.GraphTrace
