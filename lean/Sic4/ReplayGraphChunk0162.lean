import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 168257 through 169280. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval168256 : Range fixed 168256 128 := verified_hot (by decide +kernel)
private theorem interval168384 : Range fixed 168384 128 := verified_hot (by decide +kernel)
private theorem interval168512 : Range fixed 168512 128 := verified_hot (by decide +kernel)
private theorem interval168640 : Range fixed 168640 128 := verified_hot (by decide +kernel)
private theorem interval168768 : Range fixed 168768 128 := verified_hot (by decide +kernel)
private theorem interval168896 : Range fixed 168896 128 := verified_hot (by decide +kernel)
private theorem interval169024 : Range fixed 169024 128 := verified_hot (by decide +kernel)
private theorem interval169152 : Range fixed 169152 128 := verified_hot (by decide +kernel)

theorem page162 : Range fixed 168256 1024 :=
  (((interval168256.append interval168384).append (interval168512.append interval168640)).append ((interval168768.append interval168896).append (interval169024.append interval169152)))

end Sic4.Anchor.Replay.GraphTrace
