import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 151873 through 152896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval151872 : Range fixed 151872 128 := verified_hot (by decide +kernel)
private theorem interval152000 : Range fixed 152000 128 := verified_hot (by decide +kernel)
private theorem interval152128 : Range fixed 152128 128 := verified_hot (by decide +kernel)
private theorem interval152256 : Range fixed 152256 128 := verified_hot (by decide +kernel)
private theorem interval152384 : Range fixed 152384 128 := verified_hot (by decide +kernel)
private theorem interval152512 : Range fixed 152512 128 := verified_hot (by decide +kernel)
private theorem interval152640 : Range fixed 152640 128 := verified_hot (by decide +kernel)
private theorem interval152768 : Range fixed 152768 128 := verified_hot (by decide +kernel)

theorem page146 : Range fixed 151872 1024 :=
  (((interval151872.append interval152000).append (interval152128.append interval152256)).append ((interval152384.append interval152512).append (interval152640.append interval152768)))

end Sic4.Anchor.Replay.GraphTrace
