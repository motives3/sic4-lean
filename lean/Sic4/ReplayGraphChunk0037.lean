import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 40257 through 41280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval40256 : Range fixed 40256 128 := verified_hot (by decide +kernel)
private theorem interval40384 : Range fixed 40384 128 := verified_hot (by decide +kernel)
private theorem interval40512 : Range fixed 40512 128 := verified_hot (by decide +kernel)
private theorem interval40640 : Range fixed 40640 128 := verified_hot (by decide +kernel)
private theorem interval40768 : Range fixed 40768 128 := verified_hot (by decide +kernel)
private theorem interval40896 : Range fixed 40896 128 := verified_hot (by decide +kernel)
private theorem interval41024 : Range fixed 41024 128 := verified_hot (by decide +kernel)
private theorem interval41152 : Range fixed 41152 128 := verified_hot (by decide +kernel)

theorem page37 : Range fixed 40256 1024 :=
  (((interval40256.append interval40384).append (interval40512.append interval40640)).append ((interval40768.append interval40896).append (interval41024.append interval41152)))

end Sic4.Anchor.Replay.GraphTrace
