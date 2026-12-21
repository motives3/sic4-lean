import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 255297 through 256320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval255296 : Range fixed 255296 128 := verified_hot (by decide +kernel)
private theorem interval255424 : Range fixed 255424 128 := verified_hot (by decide +kernel)
private theorem interval255552 : Range fixed 255552 128 := verified_hot (by decide +kernel)
private theorem interval255680 : Range fixed 255680 128 := verified_hot (by decide +kernel)
private theorem interval255808 : Range fixed 255808 128 := verified_hot (by decide +kernel)
private theorem interval255936 : Range fixed 255936 128 := verified_hot (by decide +kernel)
private theorem interval256064 : Range fixed 256064 128 := verified_hot (by decide +kernel)
private theorem interval256192 : Range fixed 256192 128 := verified_hot (by decide +kernel)

theorem page247 : Range fixed 255296 1024 :=
  (((interval255296.append interval255424).append (interval255552.append interval255680)).append ((interval255808.append interval255936).append (interval256064.append interval256192)))

end Sic4.Anchor.Replay.GraphTrace
