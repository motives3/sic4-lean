import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 540993 through 542016. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval540992 : Range fixed 540992 128 := verified_hot (by decide +kernel)
private theorem interval541120 : Range fixed 541120 128 := verified_hot (by decide +kernel)
private theorem interval541248 : Range fixed 541248 128 := verified_hot (by decide +kernel)
private theorem interval541376 : Range fixed 541376 128 := verified_hot (by decide +kernel)
private theorem interval541504 : Range fixed 541504 128 := verified_hot (by decide +kernel)
private theorem interval541632 : Range fixed 541632 128 := verified_hot (by decide +kernel)
private theorem interval541760 : Range fixed 541760 128 := verified_hot (by decide +kernel)
private theorem interval541888 : Range fixed 541888 128 := verified_hot (by decide +kernel)

theorem page526 : Range fixed 540992 1024 :=
  (((interval540992.append interval541120).append (interval541248.append interval541376)).append ((interval541504.append interval541632).append (interval541760.append interval541888)))

end Sic4.Anchor.Replay.GraphTrace
