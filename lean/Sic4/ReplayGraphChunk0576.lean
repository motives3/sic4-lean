import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 592193 through 593216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval592192 : Range fixed 592192 128 := verified_hot (by decide +kernel)
private theorem interval592320 : Range fixed 592320 128 := verified_hot (by decide +kernel)
private theorem interval592448 : Range fixed 592448 128 := verified_hot (by decide +kernel)
private theorem interval592576 : Range fixed 592576 128 := verified_hot (by decide +kernel)
private theorem interval592704 : Range fixed 592704 128 := verified_hot (by decide +kernel)
private theorem interval592832 : Range fixed 592832 128 := verified_hot (by decide +kernel)
private theorem interval592960 : Range fixed 592960 128 := verified_hot (by decide +kernel)
private theorem interval593088 : Range fixed 593088 128 := verified_hot (by decide +kernel)

theorem page576 : Range fixed 592192 1024 :=
  (((interval592192.append interval592320).append (interval592448.append interval592576)).append ((interval592704.append interval592832).append (interval592960.append interval593088)))

end Sic4.Anchor.Replay.GraphTrace
