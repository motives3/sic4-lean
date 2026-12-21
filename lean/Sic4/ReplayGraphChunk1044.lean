import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1071425 through 1072448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1071424 : Range fixed 1071424 128 := verified_hot (by decide +kernel)
private theorem interval1071552 : Range fixed 1071552 128 := verified_hot (by decide +kernel)
private theorem interval1071680 : Range fixed 1071680 128 := verified_hot (by decide +kernel)
private theorem interval1071808 : Range fixed 1071808 128 := verified_hot (by decide +kernel)
private theorem interval1071936 : Range fixed 1071936 128 := verified_hot (by decide +kernel)
private theorem interval1072064 : Range fixed 1072064 128 := verified_hot (by decide +kernel)
private theorem interval1072192 : Range fixed 1072192 128 := verified_hot (by decide +kernel)
private theorem interval1072320 : Range fixed 1072320 128 := verified_hot (by decide +kernel)

theorem page1044 : Range fixed 1071424 1024 :=
  (((interval1071424.append interval1071552).append (interval1071680.append interval1071808)).append ((interval1071936.append interval1072064).append (interval1072192.append interval1072320)))

end Sic4.Anchor.Replay.GraphTrace
