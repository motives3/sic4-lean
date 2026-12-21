import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1048897 through 1049920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1048896 : Range fixed 1048896 128 := verified_hot (by decide +kernel)
private theorem interval1049024 : Range fixed 1049024 128 := verified_hot (by decide +kernel)
private theorem interval1049152 : Range fixed 1049152 128 := verified_hot (by decide +kernel)
private theorem interval1049280 : Range fixed 1049280 128 := verified_hot (by decide +kernel)
private theorem interval1049408 : Range fixed 1049408 128 := verified_hot (by decide +kernel)
private theorem interval1049536 : Range fixed 1049536 128 := verified_hot (by decide +kernel)
private theorem interval1049664 : Range fixed 1049664 128 := verified_hot (by decide +kernel)
private theorem interval1049792 : Range fixed 1049792 128 := verified_hot (by decide +kernel)

theorem page1022 : Range fixed 1048896 1024 :=
  (((interval1048896.append interval1049024).append (interval1049152.append interval1049280)).append ((interval1049408.append interval1049536).append (interval1049664.append interval1049792)))

end Sic4.Anchor.Replay.GraphTrace
