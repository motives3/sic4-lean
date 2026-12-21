import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 301377 through 302400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval301376 : Range fixed 301376 128 := verified_hot (by decide +kernel)
private theorem interval301504 : Range fixed 301504 128 := verified_hot (by decide +kernel)
private theorem interval301632 : Range fixed 301632 128 := verified_hot (by decide +kernel)
private theorem interval301760 : Range fixed 301760 128 := verified_hot (by decide +kernel)
private theorem interval301888 : Range fixed 301888 128 := verified_hot (by decide +kernel)
private theorem interval302016 : Range fixed 302016 128 := verified_hot (by decide +kernel)
private theorem interval302144 : Range fixed 302144 128 := verified_hot (by decide +kernel)
private theorem interval302272 : Range fixed 302272 128 := verified_hot (by decide +kernel)

theorem page292 : Range fixed 301376 1024 :=
  (((interval301376.append interval301504).append (interval301632.append interval301760)).append ((interval301888.append interval302016).append (interval302144.append interval302272)))

end Sic4.Anchor.Replay.GraphTrace
