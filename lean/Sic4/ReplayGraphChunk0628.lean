import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 645441 through 646464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval645440 : Range fixed 645440 128 := verified_hot (by decide +kernel)
private theorem interval645568 : Range fixed 645568 128 := verified_hot (by decide +kernel)
private theorem interval645696 : Range fixed 645696 128 := verified_hot (by decide +kernel)
private theorem interval645824 : Range fixed 645824 128 := verified_hot (by decide +kernel)
private theorem interval645952 : Range fixed 645952 128 := verified_hot (by decide +kernel)
private theorem interval646080 : Range fixed 646080 128 := verified_hot (by decide +kernel)
private theorem interval646208 : Range fixed 646208 128 := verified_hot (by decide +kernel)
private theorem interval646336 : Range fixed 646336 128 := verified_hot (by decide +kernel)

theorem page628 : Range fixed 645440 1024 :=
  (((interval645440.append interval645568).append (interval645696.append interval645824)).append ((interval645952.append interval646080).append (interval646208.append interval646336)))

end Sic4.Anchor.Replay.GraphTrace
