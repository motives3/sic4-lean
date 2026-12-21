import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 58689 through 59712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval58688 : Range fixed 58688 128 := verified_hot (by decide +kernel)
private theorem interval58816 : Range fixed 58816 128 := verified_hot (by decide +kernel)
private theorem interval58944 : Range fixed 58944 128 := verified_hot (by decide +kernel)
private theorem interval59072 : Range fixed 59072 128 := verified_hot (by decide +kernel)
private theorem interval59200 : Range fixed 59200 128 := verified_hot (by decide +kernel)
private theorem interval59328 : Range fixed 59328 128 := verified_hot (by decide +kernel)
private theorem interval59456 : Range fixed 59456 128 := verified_hot (by decide +kernel)
private theorem interval59584 : Range fixed 59584 128 := verified_hot (by decide +kernel)

theorem page55 : Range fixed 58688 1024 :=
  (((interval58688.append interval58816).append (interval58944.append interval59072)).append ((interval59200.append interval59328).append (interval59456.append interval59584)))

end Sic4.Anchor.Replay.GraphTrace
