import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 834881 through 835904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval834880 : Range fixed 834880 128 := verified_hot (by decide +kernel)
private theorem interval835008 : Range fixed 835008 128 := verified_hot (by decide +kernel)
private theorem interval835136 : Range fixed 835136 128 := verified_hot (by decide +kernel)
private theorem interval835264 : Range fixed 835264 128 := verified_hot (by decide +kernel)
private theorem interval835392 : Range fixed 835392 128 := verified_hot (by decide +kernel)
private theorem interval835520 : Range fixed 835520 128 := verified_hot (by decide +kernel)
private theorem interval835648 : Range fixed 835648 128 := verified_hot (by decide +kernel)
private theorem interval835776 : Range fixed 835776 128 := verified_hot (by decide +kernel)

theorem page813 : Range fixed 834880 1024 :=
  (((interval834880.append interval835008).append (interval835136.append interval835264)).append ((interval835392.append interval835520).append (interval835648.append interval835776)))

end Sic4.Anchor.Replay.GraphTrace
