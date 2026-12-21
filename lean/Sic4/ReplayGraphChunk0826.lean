import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 848193 through 849216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval848192 : Range fixed 848192 128 := verified_hot (by decide +kernel)
private theorem interval848320 : Range fixed 848320 128 := verified_hot (by decide +kernel)
private theorem interval848448 : Range fixed 848448 128 := verified_hot (by decide +kernel)
private theorem interval848576 : Range fixed 848576 128 := verified_hot (by decide +kernel)
private theorem interval848704 : Range fixed 848704 128 := verified_hot (by decide +kernel)
private theorem interval848832 : Range fixed 848832 128 := verified_hot (by decide +kernel)
private theorem interval848960 : Range fixed 848960 128 := verified_hot (by decide +kernel)
private theorem interval849088 : Range fixed 849088 128 := verified_hot (by decide +kernel)

theorem page826 : Range fixed 848192 1024 :=
  (((interval848192.append interval848320).append (interval848448.append interval848576)).append ((interval848704.append interval848832).append (interval848960.append interval849088)))

end Sic4.Anchor.Replay.GraphTrace
