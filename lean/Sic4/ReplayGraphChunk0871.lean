import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 894273 through 895296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval894272 : Range fixed 894272 128 := verified_hot (by decide +kernel)
private theorem interval894400 : Range fixed 894400 128 := verified_hot (by decide +kernel)
private theorem interval894528 : Range fixed 894528 128 := verified_hot (by decide +kernel)
private theorem interval894656 : Range fixed 894656 128 := verified_hot (by decide +kernel)
private theorem interval894784 : Range fixed 894784 128 := verified_hot (by decide +kernel)
private theorem interval894912 : Range fixed 894912 128 := verified_hot (by decide +kernel)
private theorem interval895040 : Range fixed 895040 128 := verified_hot (by decide +kernel)
private theorem interval895168 : Range fixed 895168 128 := verified_hot (by decide +kernel)

theorem page871 : Range fixed 894272 1024 :=
  (((interval894272.append interval894400).append (interval894528.append interval894656)).append ((interval894784.append interval894912).append (interval895040.append interval895168)))

end Sic4.Anchor.Replay.GraphTrace
