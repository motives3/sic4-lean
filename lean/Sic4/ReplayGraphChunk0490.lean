import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 504129 through 505152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval504128 : Range fixed 504128 128 := verified_hot (by decide +kernel)
private theorem interval504256 : Range fixed 504256 128 := verified_hot (by decide +kernel)
private theorem interval504384 : Range fixed 504384 128 := verified_hot (by decide +kernel)
private theorem interval504512 : Range fixed 504512 128 := verified_hot (by decide +kernel)
private theorem interval504640 : Range fixed 504640 128 := verified_hot (by decide +kernel)
private theorem interval504768 : Range fixed 504768 128 := verified_hot (by decide +kernel)
private theorem interval504896 : Range fixed 504896 128 := verified_hot (by decide +kernel)
private theorem interval505024 : Range fixed 505024 128 := verified_hot (by decide +kernel)

theorem page490 : Range fixed 504128 1024 :=
  (((interval504128.append interval504256).append (interval504384.append interval504512)).append ((interval504640.append interval504768).append (interval504896.append interval505024)))

end Sic4.Anchor.Replay.GraphTrace
