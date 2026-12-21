import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 630081 through 631104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval630080 : Range fixed 630080 128 := verified_hot (by decide +kernel)
private theorem interval630208 : Range fixed 630208 128 := verified_hot (by decide +kernel)
private theorem interval630336 : Range fixed 630336 128 := verified_hot (by decide +kernel)
private theorem interval630464 : Range fixed 630464 128 := verified_hot (by decide +kernel)
private theorem interval630592 : Range fixed 630592 128 := verified_hot (by decide +kernel)
private theorem interval630720 : Range fixed 630720 128 := verified_hot (by decide +kernel)
private theorem interval630848 : Range fixed 630848 128 := verified_hot (by decide +kernel)
private theorem interval630976 : Range fixed 630976 128 := verified_hot (by decide +kernel)

theorem page613 : Range fixed 630080 1024 :=
  (((interval630080.append interval630208).append (interval630336.append interval630464)).append ((interval630592.append interval630720).append (interval630848.append interval630976)))

end Sic4.Anchor.Replay.GraphTrace
