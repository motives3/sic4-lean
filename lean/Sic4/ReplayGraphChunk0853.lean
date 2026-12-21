import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 875841 through 876864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval875840 : Range fixed 875840 128 := verified_hot (by decide +kernel)
private theorem interval875968 : Range fixed 875968 128 := verified_hot (by decide +kernel)
private theorem interval876096 : Range fixed 876096 128 := verified_hot (by decide +kernel)
private theorem interval876224 : Range fixed 876224 128 := verified_hot (by decide +kernel)
private theorem interval876352 : Range fixed 876352 128 := verified_hot (by decide +kernel)
private theorem interval876480 : Range fixed 876480 128 := verified_hot (by decide +kernel)
private theorem interval876608 : Range fixed 876608 128 := verified_hot (by decide +kernel)
private theorem interval876736 : Range fixed 876736 128 := verified_hot (by decide +kernel)

theorem page853 : Range fixed 875840 1024 :=
  (((interval875840.append interval875968).append (interval876096.append interval876224)).append ((interval876352.append interval876480).append (interval876608.append interval876736)))

end Sic4.Anchor.Replay.GraphTrace
