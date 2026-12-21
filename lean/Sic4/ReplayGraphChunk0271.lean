import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 279873 through 280896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval279872 : Range fixed 279872 128 := verified_hot (by decide +kernel)
private theorem interval280000 : Range fixed 280000 128 := verified_hot (by decide +kernel)
private theorem interval280128 : Range fixed 280128 128 := verified_hot (by decide +kernel)
private theorem interval280256 : Range fixed 280256 128 := verified_hot (by decide +kernel)
private theorem interval280384 : Range fixed 280384 128 := verified_hot (by decide +kernel)
private theorem interval280512 : Range fixed 280512 128 := verified_hot (by decide +kernel)
private theorem interval280640 : Range fixed 280640 128 := verified_hot (by decide +kernel)
private theorem interval280768 : Range fixed 280768 128 := verified_hot (by decide +kernel)

theorem page271 : Range fixed 279872 1024 :=
  (((interval279872.append interval280000).append (interval280128.append interval280256)).append ((interval280384.append interval280512).append (interval280640.append interval280768)))

end Sic4.Anchor.Replay.GraphTrace
