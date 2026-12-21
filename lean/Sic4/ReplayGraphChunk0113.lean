import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 118081 through 119104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval118080 : Range fixed 118080 128 := verified_hot (by decide +kernel)
private theorem interval118208 : Range fixed 118208 128 := verified_hot (by decide +kernel)
private theorem interval118336 : Range fixed 118336 128 := verified_hot (by decide +kernel)
private theorem interval118464 : Range fixed 118464 128 := verified_hot (by decide +kernel)
private theorem interval118592 : Range fixed 118592 128 := verified_hot (by decide +kernel)
private theorem interval118720 : Range fixed 118720 128 := verified_hot (by decide +kernel)
private theorem interval118848 : Range fixed 118848 128 := verified_hot (by decide +kernel)
private theorem interval118976 : Range fixed 118976 128 := verified_hot (by decide +kernel)

theorem page113 : Range fixed 118080 1024 :=
  (((interval118080.append interval118208).append (interval118336.append interval118464)).append ((interval118592.append interval118720).append (interval118848.append interval118976)))

end Sic4.Anchor.Replay.GraphTrace
