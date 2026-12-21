import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 342337 through 343360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval342336 : Range fixed 342336 128 := verified_hot (by decide +kernel)
private theorem interval342464 : Range fixed 342464 128 := verified_hot (by decide +kernel)
private theorem interval342592 : Range fixed 342592 128 := verified_hot (by decide +kernel)
private theorem interval342720 : Range fixed 342720 128 := verified_hot (by decide +kernel)
private theorem interval342848 : Range fixed 342848 128 := verified_hot (by decide +kernel)
private theorem interval342976 : Range fixed 342976 128 := verified_hot (by decide +kernel)
private theorem interval343104 : Range fixed 343104 128 := verified_hot (by decide +kernel)
private theorem interval343232 : Range fixed 343232 128 := verified_hot (by decide +kernel)

theorem page332 : Range fixed 342336 1024 :=
  (((interval342336.append interval342464).append (interval342592.append interval342720)).append ((interval342848.append interval342976).append (interval343104.append interval343232)))

end Sic4.Anchor.Replay.GraphTrace
