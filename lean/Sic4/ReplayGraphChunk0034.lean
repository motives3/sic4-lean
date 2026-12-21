import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 37185 through 38208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval37184 : Range fixed 37184 128 := verified_hot (by decide +kernel)
private theorem interval37312 : Range fixed 37312 128 := verified_hot (by decide +kernel)
private theorem interval37440 : Range fixed 37440 128 := verified_hot (by decide +kernel)
private theorem interval37568 : Range fixed 37568 128 := verified_hot (by decide +kernel)
private theorem interval37696 : Range fixed 37696 128 := verified_hot (by decide +kernel)
private theorem interval37824 : Range fixed 37824 128 := verified_hot (by decide +kernel)
private theorem interval37952 : Range fixed 37952 128 := verified_hot (by decide +kernel)
private theorem interval38080 : Range fixed 38080 128 := verified_hot (by decide +kernel)

theorem page34 : Range fixed 37184 1024 :=
  (((interval37184.append interval37312).append (interval37440.append interval37568)).append ((interval37696.append interval37824).append (interval37952.append interval38080)))

end Sic4.Anchor.Replay.GraphTrace
