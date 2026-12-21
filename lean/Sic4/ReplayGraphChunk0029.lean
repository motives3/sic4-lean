import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 32065 through 33088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval32064 : Range fixed 32064 128 := verified_hot (by decide +kernel)
private theorem interval32192 : Range fixed 32192 128 := verified_hot (by decide +kernel)
private theorem interval32320 : Range fixed 32320 128 := verified_hot (by decide +kernel)
private theorem interval32448 : Range fixed 32448 128 := verified_hot (by decide +kernel)
private theorem interval32576 : Range fixed 32576 128 := verified_hot (by decide +kernel)
private theorem interval32704 : Range fixed 32704 128 := verified_hot (by decide +kernel)
private theorem interval32832 : Range fixed 32832 128 := verified_hot (by decide +kernel)
private theorem interval32960 : Range fixed 32960 128 := verified_hot (by decide +kernel)

theorem page29 : Range fixed 32064 1024 :=
  (((interval32064.append interval32192).append (interval32320.append interval32448)).append ((interval32576.append interval32704).append (interval32832.append interval32960)))

end Sic4.Anchor.Replay.GraphTrace
