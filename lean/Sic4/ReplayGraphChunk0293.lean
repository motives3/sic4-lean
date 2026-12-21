import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 302401 through 303424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval302400 : Range fixed 302400 128 := verified_hot (by decide +kernel)
private theorem interval302528 : Range fixed 302528 128 := verified_hot (by decide +kernel)
private theorem interval302656 : Range fixed 302656 128 := verified_hot (by decide +kernel)
private theorem interval302784 : Range fixed 302784 128 := verified_hot (by decide +kernel)
private theorem interval302912 : Range fixed 302912 128 := verified_hot (by decide +kernel)
private theorem interval303040 : Range fixed 303040 128 := verified_hot (by decide +kernel)
private theorem interval303168 : Range fixed 303168 128 := verified_hot (by decide +kernel)
private theorem interval303296 : Range fixed 303296 128 := verified_hot (by decide +kernel)

theorem page293 : Range fixed 302400 1024 :=
  (((interval302400.append interval302528).append (interval302656.append interval302784)).append ((interval302912.append interval303040).append (interval303168.append interval303296)))

end Sic4.Anchor.Replay.GraphTrace
