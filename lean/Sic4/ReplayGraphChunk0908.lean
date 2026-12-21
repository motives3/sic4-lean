import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 932161 through 933184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval932160 : Range fixed 932160 128 := verified_hot (by decide +kernel)
private theorem interval932288 : Range fixed 932288 128 := verified_hot (by decide +kernel)
private theorem interval932416 : Range fixed 932416 128 := verified_hot (by decide +kernel)
private theorem interval932544 : Range fixed 932544 128 := verified_hot (by decide +kernel)
private theorem interval932672 : Range fixed 932672 128 := verified_hot (by decide +kernel)
private theorem interval932800 : Range fixed 932800 128 := verified_hot (by decide +kernel)
private theorem interval932928 : Range fixed 932928 128 := verified_hot (by decide +kernel)
private theorem interval933056 : Range fixed 933056 128 := verified_hot (by decide +kernel)

theorem page908 : Range fixed 932160 1024 :=
  (((interval932160.append interval932288).append (interval932416.append interval932544)).append ((interval932672.append interval932800).append (interval932928.append interval933056)))

end Sic4.Anchor.Replay.GraphTrace
