import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 957761 through 958784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval957760 : Range fixed 957760 128 := verified_hot (by decide +kernel)
private theorem interval957888 : Range fixed 957888 128 := verified_hot (by decide +kernel)
private theorem interval958016 : Range fixed 958016 128 := verified_hot (by decide +kernel)
private theorem interval958144 : Range fixed 958144 128 := verified_hot (by decide +kernel)
private theorem interval958272 : Range fixed 958272 128 := verified_hot (by decide +kernel)
private theorem interval958400 : Range fixed 958400 128 := verified_hot (by decide +kernel)
private theorem interval958528 : Range fixed 958528 128 := verified_hot (by decide +kernel)
private theorem interval958656 : Range fixed 958656 128 := verified_hot (by decide +kernel)

theorem page933 : Range fixed 957760 1024 :=
  (((interval957760.append interval957888).append (interval958016.append interval958144)).append ((interval958272.append interval958400).append (interval958528.append interval958656)))

end Sic4.Anchor.Replay.GraphTrace
