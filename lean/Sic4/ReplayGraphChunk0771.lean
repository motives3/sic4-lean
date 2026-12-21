import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 791873 through 792896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval791872 : Range fixed 791872 128 := verified_hot (by decide +kernel)
private theorem interval792000 : Range fixed 792000 128 := verified_hot (by decide +kernel)
private theorem interval792128 : Range fixed 792128 128 := verified_hot (by decide +kernel)
private theorem interval792256 : Range fixed 792256 128 := verified_hot (by decide +kernel)
private theorem interval792384 : Range fixed 792384 128 := verified_hot (by decide +kernel)
private theorem interval792512 : Range fixed 792512 128 := verified_hot (by decide +kernel)
private theorem interval792640 : Range fixed 792640 128 := verified_hot (by decide +kernel)
private theorem interval792768 : Range fixed 792768 128 := verified_hot (by decide +kernel)

theorem page771 : Range fixed 791872 1024 :=
  (((interval791872.append interval792000).append (interval792128.append interval792256)).append ((interval792384.append interval792512).append (interval792640.append interval792768)))

end Sic4.Anchor.Replay.GraphTrace
