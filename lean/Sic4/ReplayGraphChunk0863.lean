import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 886081 through 887104. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval886080 : Range fixed 886080 128 := verified_hot (by decide +kernel)
private theorem interval886208 : Range fixed 886208 128 := verified_hot (by decide +kernel)
private theorem interval886336 : Range fixed 886336 128 := verified_hot (by decide +kernel)
private theorem interval886464 : Range fixed 886464 128 := verified_hot (by decide +kernel)
private theorem interval886592 : Range fixed 886592 128 := verified_hot (by decide +kernel)
private theorem interval886720 : Range fixed 886720 128 := verified_hot (by decide +kernel)
private theorem interval886848 : Range fixed 886848 128 := verified_hot (by decide +kernel)
private theorem interval886976 : Range fixed 886976 128 := verified_hot (by decide +kernel)

theorem page863 : Range fixed 886080 1024 :=
  (((interval886080.append interval886208).append (interval886336.append interval886464)).append ((interval886592.append interval886720).append (interval886848.append interval886976)))

end Sic4.Anchor.Replay.GraphTrace
