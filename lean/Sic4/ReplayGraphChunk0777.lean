import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 798017 through 799040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval798016 : Range fixed 798016 128 := verified_hot (by decide +kernel)
private theorem interval798144 : Range fixed 798144 128 := verified_hot (by decide +kernel)
private theorem interval798272 : Range fixed 798272 128 := verified_hot (by decide +kernel)
private theorem interval798400 : Range fixed 798400 128 := verified_hot (by decide +kernel)
private theorem interval798528 : Range fixed 798528 128 := verified_hot (by decide +kernel)
private theorem interval798656 : Range fixed 798656 128 := verified_hot (by decide +kernel)
private theorem interval798784 : Range fixed 798784 128 := verified_hot (by decide +kernel)
private theorem interval798912 : Range fixed 798912 128 := verified_hot (by decide +kernel)

theorem page777 : Range fixed 798016 1024 :=
  (((interval798016.append interval798144).append (interval798272.append interval798400)).append ((interval798528.append interval798656).append (interval798784.append interval798912)))

end Sic4.Anchor.Replay.GraphTrace
