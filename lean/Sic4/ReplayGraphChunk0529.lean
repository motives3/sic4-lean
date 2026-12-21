import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 544065 through 545088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval544064 : Range fixed 544064 128 := verified_hot (by decide +kernel)
private theorem interval544192 : Range fixed 544192 128 := verified_hot (by decide +kernel)
private theorem interval544320 : Range fixed 544320 128 := verified_hot (by decide +kernel)
private theorem interval544448 : Range fixed 544448 128 := verified_hot (by decide +kernel)
private theorem interval544576 : Range fixed 544576 128 := verified_hot (by decide +kernel)
private theorem interval544704 : Range fixed 544704 128 := verified_hot (by decide +kernel)
private theorem interval544832 : Range fixed 544832 128 := verified_hot (by decide +kernel)
private theorem interval544960 : Range fixed 544960 128 := verified_hot (by decide +kernel)

theorem page529 : Range fixed 544064 1024 :=
  (((interval544064.append interval544192).append (interval544320.append interval544448)).append ((interval544576.append interval544704).append (interval544832.append interval544960)))

end Sic4.Anchor.Replay.GraphTrace
