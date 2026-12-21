import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 499009 through 500032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval499008 : Range fixed 499008 128 := verified_hot (by decide +kernel)
private theorem interval499136 : Range fixed 499136 128 := verified_hot (by decide +kernel)
private theorem interval499264 : Range fixed 499264 128 := verified_hot (by decide +kernel)
private theorem interval499392 : Range fixed 499392 128 := verified_hot (by decide +kernel)
private theorem interval499520 : Range fixed 499520 128 := verified_hot (by decide +kernel)
private theorem interval499648 : Range fixed 499648 128 := verified_hot (by decide +kernel)
private theorem interval499776 : Range fixed 499776 128 := verified_hot (by decide +kernel)
private theorem interval499904 : Range fixed 499904 128 := verified_hot (by decide +kernel)

theorem page485 : Range fixed 499008 1024 :=
  (((interval499008.append interval499136).append (interval499264.append interval499392)).append ((interval499520.append interval499648).append (interval499776.append interval499904)))

end Sic4.Anchor.Replay.GraphTrace
