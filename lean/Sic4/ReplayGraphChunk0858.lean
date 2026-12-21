import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 880961 through 881984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval880960 : Range fixed 880960 128 := verified_hot (by decide +kernel)
private theorem interval881088 : Range fixed 881088 128 := verified_hot (by decide +kernel)
private theorem interval881216 : Range fixed 881216 128 := verified_hot (by decide +kernel)
private theorem interval881344 : Range fixed 881344 128 := verified_hot (by decide +kernel)
private theorem interval881472 : Range fixed 881472 128 := verified_hot (by decide +kernel)
private theorem interval881600 : Range fixed 881600 128 := verified_hot (by decide +kernel)
private theorem interval881728 : Range fixed 881728 128 := verified_hot (by decide +kernel)
private theorem interval881856 : Range fixed 881856 128 := verified_hot (by decide +kernel)

theorem page858 : Range fixed 880960 1024 :=
  (((interval880960.append interval881088).append (interval881216.append interval881344)).append ((interval881472.append interval881600).append (interval881728.append interval881856)))

end Sic4.Anchor.Replay.GraphTrace
