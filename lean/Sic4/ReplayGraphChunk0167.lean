import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 173377 through 174400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval173376 : Range fixed 173376 128 := verified_hot (by decide +kernel)
private theorem interval173504 : Range fixed 173504 128 := verified_hot (by decide +kernel)
private theorem interval173632 : Range fixed 173632 128 := verified_hot (by decide +kernel)
private theorem interval173760 : Range fixed 173760 128 := verified_hot (by decide +kernel)
private theorem interval173888 : Range fixed 173888 128 := verified_hot (by decide +kernel)
private theorem interval174016 : Range fixed 174016 128 := verified_hot (by decide +kernel)
private theorem interval174144 : Range fixed 174144 128 := verified_hot (by decide +kernel)
private theorem interval174272 : Range fixed 174272 128 := verified_hot (by decide +kernel)

theorem page167 : Range fixed 173376 1024 :=
  (((interval173376.append interval173504).append (interval173632.append interval173760)).append ((interval173888.append interval174016).append (interval174144.append interval174272)))

end Sic4.Anchor.Replay.GraphTrace
