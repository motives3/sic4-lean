import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 414017 through 415040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval414016 : Range fixed 414016 128 := verified_hot (by decide +kernel)
private theorem interval414144 : Range fixed 414144 128 := verified_hot (by decide +kernel)
private theorem interval414272 : Range fixed 414272 128 := verified_hot (by decide +kernel)
private theorem interval414400 : Range fixed 414400 128 := verified_hot (by decide +kernel)
private theorem interval414528 : Range fixed 414528 128 := verified_hot (by decide +kernel)
private theorem interval414656 : Range fixed 414656 128 := verified_hot (by decide +kernel)
private theorem interval414784 : Range fixed 414784 128 := verified_hot (by decide +kernel)
private theorem interval414912 : Range fixed 414912 128 := verified_hot (by decide +kernel)

theorem page402 : Range fixed 414016 1024 :=
  (((interval414016.append interval414144).append (interval414272.append interval414400)).append ((interval414528.append interval414656).append (interval414784.append interval414912)))

end Sic4.Anchor.Replay.GraphTrace
