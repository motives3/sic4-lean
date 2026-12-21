import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 997697 through 998720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval997696 : Range fixed 997696 128 := verified_hot (by decide +kernel)
private theorem interval997824 : Range fixed 997824 128 := verified_hot (by decide +kernel)
private theorem interval997952 : Range fixed 997952 128 := verified_hot (by decide +kernel)
private theorem interval998080 : Range fixed 998080 128 := verified_hot (by decide +kernel)
private theorem interval998208 : Range fixed 998208 128 := verified_hot (by decide +kernel)
private theorem interval998336 : Range fixed 998336 128 := verified_hot (by decide +kernel)
private theorem interval998464 : Range fixed 998464 128 := verified_hot (by decide +kernel)
private theorem interval998592 : Range fixed 998592 128 := verified_hot (by decide +kernel)

theorem page972 : Range fixed 997696 1024 :=
  (((interval997696.append interval997824).append (interval997952.append interval998080)).append ((interval998208.append interval998336).append (interval998464.append interval998592)))

end Sic4.Anchor.Replay.GraphTrace
