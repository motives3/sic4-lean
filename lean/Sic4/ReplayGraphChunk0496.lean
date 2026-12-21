import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 510273 through 511296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval510272 : Range fixed 510272 128 := verified_hot (by decide +kernel)
private theorem interval510400 : Range fixed 510400 128 := verified_hot (by decide +kernel)
private theorem interval510528 : Range fixed 510528 128 := verified_hot (by decide +kernel)
private theorem interval510656 : Range fixed 510656 128 := verified_hot (by decide +kernel)
private theorem interval510784 : Range fixed 510784 128 := verified_hot (by decide +kernel)
private theorem interval510912 : Range fixed 510912 128 := verified_hot (by decide +kernel)
private theorem interval511040 : Range fixed 511040 128 := verified_hot (by decide +kernel)
private theorem interval511168 : Range fixed 511168 128 := verified_hot (by decide +kernel)

theorem page496 : Range fixed 510272 1024 :=
  (((interval510272.append interval510400).append (interval510528.append interval510656)).append ((interval510784.append interval510912).append (interval511040.append interval511168)))

end Sic4.Anchor.Replay.GraphTrace
