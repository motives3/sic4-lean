import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 944449 through 945472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval944448 : Range fixed 944448 128 := verified_hot (by decide +kernel)
private theorem interval944576 : Range fixed 944576 128 := verified_hot (by decide +kernel)
private theorem interval944704 : Range fixed 944704 128 := verified_hot (by decide +kernel)
private theorem interval944832 : Range fixed 944832 128 := verified_hot (by decide +kernel)
private theorem interval944960 : Range fixed 944960 128 := verified_hot (by decide +kernel)
private theorem interval945088 : Range fixed 945088 128 := verified_hot (by decide +kernel)
private theorem interval945216 : Range fixed 945216 128 := verified_hot (by decide +kernel)
private theorem interval945344 : Range fixed 945344 128 := verified_hot (by decide +kernel)

theorem page920 : Range fixed 944448 1024 :=
  (((interval944448.append interval944576).append (interval944704.append interval944832)).append ((interval944960.append interval945088).append (interval945216.append interval945344)))

end Sic4.Anchor.Replay.GraphTrace
