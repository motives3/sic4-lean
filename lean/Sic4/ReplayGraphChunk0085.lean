import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 89409 through 90432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval89408 : Range fixed 89408 128 := verified_hot (by decide +kernel)
private theorem interval89536 : Range fixed 89536 128 := verified_hot (by decide +kernel)
private theorem interval89664 : Range fixed 89664 128 := verified_hot (by decide +kernel)
private theorem interval89792 : Range fixed 89792 128 := verified_hot (by decide +kernel)
private theorem interval89920 : Range fixed 89920 128 := verified_hot (by decide +kernel)
private theorem interval90048 : Range fixed 90048 128 := verified_hot (by decide +kernel)
private theorem interval90176 : Range fixed 90176 128 := verified_hot (by decide +kernel)
private theorem interval90304 : Range fixed 90304 128 := verified_hot (by decide +kernel)

theorem page85 : Range fixed 89408 1024 :=
  (((interval89408.append interval89536).append (interval89664.append interval89792)).append ((interval89920.append interval90048).append (interval90176.append interval90304)))

end Sic4.Anchor.Replay.GraphTrace
