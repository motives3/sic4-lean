import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 800065 through 801088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval800064 : Range fixed 800064 128 := verified_hot (by decide +kernel)
private theorem interval800192 : Range fixed 800192 128 := verified_hot (by decide +kernel)
private theorem interval800320 : Range fixed 800320 128 := verified_hot (by decide +kernel)
private theorem interval800448 : Range fixed 800448 128 := verified_hot (by decide +kernel)
private theorem interval800576 : Range fixed 800576 128 := verified_hot (by decide +kernel)
private theorem interval800704 : Range fixed 800704 128 := verified_hot (by decide +kernel)
private theorem interval800832 : Range fixed 800832 128 := verified_hot (by decide +kernel)
private theorem interval800960 : Range fixed 800960 128 := verified_hot (by decide +kernel)

theorem page779 : Range fixed 800064 1024 :=
  (((interval800064.append interval800192).append (interval800320.append interval800448)).append ((interval800576.append interval800704).append (interval800832.append interval800960)))

end Sic4.Anchor.Replay.GraphTrace
