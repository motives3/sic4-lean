import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 426305 through 427328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval426304 : Range fixed 426304 128 := verified_hot (by decide +kernel)
private theorem interval426432 : Range fixed 426432 128 := verified_hot (by decide +kernel)
private theorem interval426560 : Range fixed 426560 128 := verified_hot (by decide +kernel)
private theorem interval426688 : Range fixed 426688 128 := verified_hot (by decide +kernel)
private theorem interval426816 : Range fixed 426816 128 := verified_hot (by decide +kernel)
private theorem interval426944 : Range fixed 426944 128 := verified_hot (by decide +kernel)
private theorem interval427072 : Range fixed 427072 128 := verified_hot (by decide +kernel)
private theorem interval427200 : Range fixed 427200 128 := verified_hot (by decide +kernel)

theorem page414 : Range fixed 426304 1024 :=
  (((interval426304.append interval426432).append (interval426560.append interval426688)).append ((interval426816.append interval426944).append (interval427072.append interval427200)))

end Sic4.Anchor.Replay.GraphTrace
