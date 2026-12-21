import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 973121 through 974144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval973120 : Range fixed 973120 128 := verified_hot (by decide +kernel)
private theorem interval973248 : Range fixed 973248 128 := verified_hot (by decide +kernel)
private theorem interval973376 : Range fixed 973376 128 := verified_hot (by decide +kernel)
private theorem interval973504 : Range fixed 973504 128 := verified_hot (by decide +kernel)
private theorem interval973632 : Range fixed 973632 128 := verified_hot (by decide +kernel)
private theorem interval973760 : Range fixed 973760 128 := verified_hot (by decide +kernel)
private theorem interval973888 : Range fixed 973888 128 := verified_hot (by decide +kernel)
private theorem interval974016 : Range fixed 974016 128 := verified_hot (by decide +kernel)

theorem page948 : Range fixed 973120 1024 :=
  (((interval973120.append interval973248).append (interval973376.append interval973504)).append ((interval973632.append interval973760).append (interval973888.append interval974016)))

end Sic4.Anchor.Replay.GraphTrace
