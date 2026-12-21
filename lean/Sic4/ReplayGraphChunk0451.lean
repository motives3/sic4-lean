import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 464193 through 465216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval464192 : Range fixed 464192 128 := verified_hot (by decide +kernel)
private theorem interval464320 : Range fixed 464320 128 := verified_hot (by decide +kernel)
private theorem interval464448 : Range fixed 464448 128 := verified_hot (by decide +kernel)
private theorem interval464576 : Range fixed 464576 128 := verified_hot (by decide +kernel)
private theorem interval464704 : Range fixed 464704 128 := verified_hot (by decide +kernel)
private theorem interval464832 : Range fixed 464832 128 := verified_hot (by decide +kernel)
private theorem interval464960 : Range fixed 464960 128 := verified_hot (by decide +kernel)
private theorem interval465088 : Range fixed 465088 128 := verified_hot (by decide +kernel)

theorem page451 : Range fixed 464192 1024 :=
  (((interval464192.append interval464320).append (interval464448.append interval464576)).append ((interval464704.append interval464832).append (interval464960.append interval465088)))

end Sic4.Anchor.Replay.GraphTrace
