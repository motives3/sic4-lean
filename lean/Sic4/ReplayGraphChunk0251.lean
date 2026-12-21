import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 259393 through 260416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval259392 : Range fixed 259392 128 := verified_hot (by decide +kernel)
private theorem interval259520 : Range fixed 259520 128 := verified_hot (by decide +kernel)
private theorem interval259648 : Range fixed 259648 128 := verified_hot (by decide +kernel)
private theorem interval259776 : Range fixed 259776 128 := verified_hot (by decide +kernel)
private theorem interval259904 : Range fixed 259904 128 := verified_hot (by decide +kernel)
private theorem interval260032 : Range fixed 260032 128 := verified_hot (by decide +kernel)
private theorem interval260160 : Range fixed 260160 128 := verified_hot (by decide +kernel)
private theorem interval260288 : Range fixed 260288 128 := verified_hot (by decide +kernel)

theorem page251 : Range fixed 259392 1024 :=
  (((interval259392.append interval259520).append (interval259648.append interval259776)).append ((interval259904.append interval260032).append (interval260160.append interval260288)))

end Sic4.Anchor.Replay.GraphTrace
