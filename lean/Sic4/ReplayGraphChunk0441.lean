import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 453953 through 454976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval453952 : Range fixed 453952 128 := verified_hot (by decide +kernel)
private theorem interval454080 : Range fixed 454080 128 := verified_hot (by decide +kernel)
private theorem interval454208 : Range fixed 454208 128 := verified_hot (by decide +kernel)
private theorem interval454336 : Range fixed 454336 128 := verified_hot (by decide +kernel)
private theorem interval454464 : Range fixed 454464 128 := verified_hot (by decide +kernel)
private theorem interval454592 : Range fixed 454592 128 := verified_hot (by decide +kernel)
private theorem interval454720 : Range fixed 454720 128 := verified_hot (by decide +kernel)
private theorem interval454848 : Range fixed 454848 128 := verified_hot (by decide +kernel)

theorem page441 : Range fixed 453952 1024 :=
  (((interval453952.append interval454080).append (interval454208.append interval454336)).append ((interval454464.append interval454592).append (interval454720.append interval454848)))

end Sic4.Anchor.Replay.GraphTrace
