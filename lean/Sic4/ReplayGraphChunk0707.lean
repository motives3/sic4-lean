import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 726337 through 727360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval726336 : Range fixed 726336 128 := verified_hot (by decide +kernel)
private theorem interval726464 : Range fixed 726464 128 := verified_hot (by decide +kernel)
private theorem interval726592 : Range fixed 726592 128 := verified_hot (by decide +kernel)
private theorem interval726720 : Range fixed 726720 128 := verified_hot (by decide +kernel)
private theorem interval726848 : Range fixed 726848 128 := verified_hot (by decide +kernel)
private theorem interval726976 : Range fixed 726976 128 := verified_hot (by decide +kernel)
private theorem interval727104 : Range fixed 727104 128 := verified_hot (by decide +kernel)
private theorem interval727232 : Range fixed 727232 128 := verified_hot (by decide +kernel)

theorem page707 : Range fixed 726336 1024 :=
  (((interval726336.append interval726464).append (interval726592.append interval726720)).append ((interval726848.append interval726976).append (interval727104.append interval727232)))

end Sic4.Anchor.Replay.GraphTrace
