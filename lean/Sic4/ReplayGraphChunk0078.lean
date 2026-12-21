import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 82241 through 83264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval82240 : Range fixed 82240 128 := verified_hot (by decide +kernel)
private theorem interval82368 : Range fixed 82368 128 := verified_hot (by decide +kernel)
private theorem interval82496 : Range fixed 82496 128 := verified_hot (by decide +kernel)
private theorem interval82624 : Range fixed 82624 128 := verified_hot (by decide +kernel)
private theorem interval82752 : Range fixed 82752 128 := verified_hot (by decide +kernel)
private theorem interval82880 : Range fixed 82880 128 := verified_hot (by decide +kernel)
private theorem interval83008 : Range fixed 83008 128 := verified_hot (by decide +kernel)
private theorem interval83136 : Range fixed 83136 128 := verified_hot (by decide +kernel)

theorem page78 : Range fixed 82240 1024 :=
  (((interval82240.append interval82368).append (interval82496.append interval82624)).append ((interval82752.append interval82880).append (interval83008.append interval83136)))

end Sic4.Anchor.Replay.GraphTrace
