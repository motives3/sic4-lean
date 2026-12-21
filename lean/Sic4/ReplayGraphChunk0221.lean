import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 228673 through 229696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval228672 : Range fixed 228672 128 := verified_hot (by decide +kernel)
private theorem interval228800 : Range fixed 228800 128 := verified_hot (by decide +kernel)
private theorem interval228928 : Range fixed 228928 128 := verified_hot (by decide +kernel)
private theorem interval229056 : Range fixed 229056 128 := verified_hot (by decide +kernel)
private theorem interval229184 : Range fixed 229184 128 := verified_hot (by decide +kernel)
private theorem interval229312 : Range fixed 229312 128 := verified_hot (by decide +kernel)
private theorem interval229440 : Range fixed 229440 128 := verified_hot (by decide +kernel)
private theorem interval229568 : Range fixed 229568 128 := verified_hot (by decide +kernel)

theorem page221 : Range fixed 228672 1024 :=
  (((interval228672.append interval228800).append (interval228928.append interval229056)).append ((interval229184.append interval229312).append (interval229440.append interval229568)))

end Sic4.Anchor.Replay.GraphTrace
