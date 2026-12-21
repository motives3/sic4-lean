import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 816449 through 817472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval816448 : Range fixed 816448 128 := verified_hot (by decide +kernel)
private theorem interval816576 : Range fixed 816576 128 := verified_hot (by decide +kernel)
private theorem interval816704 : Range fixed 816704 128 := verified_hot (by decide +kernel)
private theorem interval816832 : Range fixed 816832 128 := verified_hot (by decide +kernel)
private theorem interval816960 : Range fixed 816960 128 := verified_hot (by decide +kernel)
private theorem interval817088 : Range fixed 817088 128 := verified_hot (by decide +kernel)
private theorem interval817216 : Range fixed 817216 128 := verified_hot (by decide +kernel)
private theorem interval817344 : Range fixed 817344 128 := verified_hot (by decide +kernel)

theorem page795 : Range fixed 816448 1024 :=
  (((interval816448.append interval816576).append (interval816704.append interval816832)).append ((interval816960.append interval817088).append (interval817216.append interval817344)))

end Sic4.Anchor.Replay.GraphTrace
