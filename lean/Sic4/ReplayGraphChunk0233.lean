import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 240961 through 241984. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval240960 : Range fixed 240960 128 := verified_hot (by decide +kernel)
private theorem interval241088 : Range fixed 241088 128 := verified_hot (by decide +kernel)
private theorem interval241216 : Range fixed 241216 128 := verified_hot (by decide +kernel)
private theorem interval241344 : Range fixed 241344 128 := verified_hot (by decide +kernel)
private theorem interval241472 : Range fixed 241472 128 := verified_hot (by decide +kernel)
private theorem interval241600 : Range fixed 241600 128 := verified_hot (by decide +kernel)
private theorem interval241728 : Range fixed 241728 128 := verified_hot (by decide +kernel)
private theorem interval241856 : Range fixed 241856 128 := verified_hot (by decide +kernel)

theorem page233 : Range fixed 240960 1024 :=
  (((interval240960.append interval241088).append (interval241216.append interval241344)).append ((interval241472.append interval241600).append (interval241728.append interval241856)))

end Sic4.Anchor.Replay.GraphTrace
