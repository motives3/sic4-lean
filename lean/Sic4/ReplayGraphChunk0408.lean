import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 420161 through 421184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval420160 : Range fixed 420160 128 := verified_hot (by decide +kernel)
private theorem interval420288 : Range fixed 420288 128 := verified_hot (by decide +kernel)
private theorem interval420416 : Range fixed 420416 128 := verified_hot (by decide +kernel)
private theorem interval420544 : Range fixed 420544 128 := verified_hot (by decide +kernel)
private theorem interval420672 : Range fixed 420672 128 := verified_hot (by decide +kernel)
private theorem interval420800 : Range fixed 420800 128 := verified_hot (by decide +kernel)
private theorem interval420928 : Range fixed 420928 128 := verified_hot (by decide +kernel)
private theorem interval421056 : Range fixed 421056 128 := verified_hot (by decide +kernel)

theorem page408 : Range fixed 420160 1024 :=
  (((interval420160.append interval420288).append (interval420416.append interval420544)).append ((interval420672.append interval420800).append (interval420928.append interval421056)))

end Sic4.Anchor.Replay.GraphTrace
