import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 806209 through 807232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval806208 : Range fixed 806208 128 := verified_hot (by decide +kernel)
private theorem interval806336 : Range fixed 806336 128 := verified_hot (by decide +kernel)
private theorem interval806464 : Range fixed 806464 128 := verified_hot (by decide +kernel)
private theorem interval806592 : Range fixed 806592 128 := verified_hot (by decide +kernel)
private theorem interval806720 : Range fixed 806720 128 := verified_hot (by decide +kernel)
private theorem interval806848 : Range fixed 806848 128 := verified_hot (by decide +kernel)
private theorem interval806976 : Range fixed 806976 128 := verified_hot (by decide +kernel)
private theorem interval807104 : Range fixed 807104 128 := verified_hot (by decide +kernel)

theorem page785 : Range fixed 806208 1024 :=
  (((interval806208.append interval806336).append (interval806464.append interval806592)).append ((interval806720.append interval806848).append (interval806976.append interval807104)))

end Sic4.Anchor.Replay.GraphTrace
