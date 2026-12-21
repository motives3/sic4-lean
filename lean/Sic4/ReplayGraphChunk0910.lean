import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 934209 through 935232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval934208 : Range fixed 934208 128 := verified_hot (by decide +kernel)
private theorem interval934336 : Range fixed 934336 128 := verified_hot (by decide +kernel)
private theorem interval934464 : Range fixed 934464 128 := verified_hot (by decide +kernel)
private theorem interval934592 : Range fixed 934592 128 := verified_hot (by decide +kernel)
private theorem interval934720 : Range fixed 934720 128 := verified_hot (by decide +kernel)
private theorem interval934848 : Range fixed 934848 128 := verified_hot (by decide +kernel)
private theorem interval934976 : Range fixed 934976 128 := verified_hot (by decide +kernel)
private theorem interval935104 : Range fixed 935104 128 := verified_hot (by decide +kernel)

theorem page910 : Range fixed 934208 1024 :=
  (((interval934208.append interval934336).append (interval934464.append interval934592)).append ((interval934720.append interval934848).append (interval934976.append interval935104)))

end Sic4.Anchor.Replay.GraphTrace
