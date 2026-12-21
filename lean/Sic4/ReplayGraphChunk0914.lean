import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 938305 through 939328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval938304 : Range fixed 938304 128 := verified_hot (by decide +kernel)
private theorem interval938432 : Range fixed 938432 128 := verified_hot (by decide +kernel)
private theorem interval938560 : Range fixed 938560 128 := verified_hot (by decide +kernel)
private theorem interval938688 : Range fixed 938688 128 := verified_hot (by decide +kernel)
private theorem interval938816 : Range fixed 938816 128 := verified_hot (by decide +kernel)
private theorem interval938944 : Range fixed 938944 128 := verified_hot (by decide +kernel)
private theorem interval939072 : Range fixed 939072 128 := verified_hot (by decide +kernel)
private theorem interval939200 : Range fixed 939200 128 := verified_hot (by decide +kernel)

theorem page914 : Range fixed 938304 1024 :=
  (((interval938304.append interval938432).append (interval938560.append interval938688)).append ((interval938816.append interval938944).append (interval939072.append interval939200)))

end Sic4.Anchor.Replay.GraphTrace
