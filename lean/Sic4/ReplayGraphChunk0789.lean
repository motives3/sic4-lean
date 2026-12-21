import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 810305 through 811328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval810304 : Range fixed 810304 128 := verified_hot (by decide +kernel)
private theorem interval810432 : Range fixed 810432 128 := verified_hot (by decide +kernel)
private theorem interval810560 : Range fixed 810560 128 := verified_hot (by decide +kernel)
private theorem interval810688 : Range fixed 810688 128 := verified_hot (by decide +kernel)
private theorem interval810816 : Range fixed 810816 128 := verified_hot (by decide +kernel)
private theorem interval810944 : Range fixed 810944 128 := verified_hot (by decide +kernel)
private theorem interval811072 : Range fixed 811072 128 := verified_hot (by decide +kernel)
private theorem interval811200 : Range fixed 811200 128 := verified_hot (by decide +kernel)

theorem page789 : Range fixed 810304 1024 :=
  (((interval810304.append interval810432).append (interval810560.append interval810688)).append ((interval810816.append interval810944).append (interval811072.append interval811200)))

end Sic4.Anchor.Replay.GraphTrace
