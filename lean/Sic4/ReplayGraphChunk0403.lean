import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 415041 through 416064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval415040 : Range fixed 415040 128 := verified_hot (by decide +kernel)
private theorem interval415168 : Range fixed 415168 128 := verified_hot (by decide +kernel)
private theorem interval415296 : Range fixed 415296 128 := verified_hot (by decide +kernel)
private theorem interval415424 : Range fixed 415424 128 := verified_hot (by decide +kernel)
private theorem interval415552 : Range fixed 415552 128 := verified_hot (by decide +kernel)
private theorem interval415680 : Range fixed 415680 128 := verified_hot (by decide +kernel)
private theorem interval415808 : Range fixed 415808 128 := verified_hot (by decide +kernel)
private theorem interval415936 : Range fixed 415936 128 := verified_hot (by decide +kernel)

theorem page403 : Range fixed 415040 1024 :=
  (((interval415040.append interval415168).append (interval415296.append interval415424)).append ((interval415552.append interval415680).append (interval415808.append interval415936)))

end Sic4.Anchor.Replay.GraphTrace
