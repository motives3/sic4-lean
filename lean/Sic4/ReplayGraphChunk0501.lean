import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 515393 through 516416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval515392 : Range fixed 515392 128 := verified_hot (by decide +kernel)
private theorem interval515520 : Range fixed 515520 128 := verified_hot (by decide +kernel)
private theorem interval515648 : Range fixed 515648 128 := verified_hot (by decide +kernel)
private theorem interval515776 : Range fixed 515776 128 := verified_hot (by decide +kernel)
private theorem interval515904 : Range fixed 515904 128 := verified_hot (by decide +kernel)
private theorem interval516032 : Range fixed 516032 128 := verified_hot (by decide +kernel)
private theorem interval516160 : Range fixed 516160 128 := verified_hot (by decide +kernel)
private theorem interval516288 : Range fixed 516288 128 := verified_hot (by decide +kernel)

theorem page501 : Range fixed 515392 1024 :=
  (((interval515392.append interval515520).append (interval515648.append interval515776)).append ((interval515904.append interval516032).append (interval516160.append interval516288)))

end Sic4.Anchor.Replay.GraphTrace
