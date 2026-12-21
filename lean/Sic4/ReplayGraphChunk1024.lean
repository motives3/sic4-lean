import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1050945 through 1051968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1050944 : Range fixed 1050944 128 := verified_hot (by decide +kernel)
private theorem interval1051072 : Range fixed 1051072 128 := verified_hot (by decide +kernel)
private theorem interval1051200 : Range fixed 1051200 128 := verified_hot (by decide +kernel)
private theorem interval1051328 : Range fixed 1051328 128 := verified_hot (by decide +kernel)
private theorem interval1051456 : Range fixed 1051456 128 := verified_hot (by decide +kernel)
private theorem interval1051584 : Range fixed 1051584 128 := verified_hot (by decide +kernel)
private theorem interval1051712 : Range fixed 1051712 128 := verified_hot (by decide +kernel)
private theorem interval1051840 : Range fixed 1051840 128 := verified_hot (by decide +kernel)

theorem page1024 : Range fixed 1050944 1024 :=
  (((interval1050944.append interval1051072).append (interval1051200.append interval1051328)).append ((interval1051456.append interval1051584).append (interval1051712.append interval1051840)))

end Sic4.Anchor.Replay.GraphTrace
