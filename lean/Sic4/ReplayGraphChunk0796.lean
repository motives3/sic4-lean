import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 817473 through 818496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval817472 : Range fixed 817472 128 := verified_hot (by decide +kernel)
private theorem interval817600 : Range fixed 817600 128 := verified_hot (by decide +kernel)
private theorem interval817728 : Range fixed 817728 128 := verified_hot (by decide +kernel)
private theorem interval817856 : Range fixed 817856 128 := verified_hot (by decide +kernel)
private theorem interval817984 : Range fixed 817984 128 := verified_hot (by decide +kernel)
private theorem interval818112 : Range fixed 818112 128 := verified_hot (by decide +kernel)
private theorem interval818240 : Range fixed 818240 128 := verified_hot (by decide +kernel)
private theorem interval818368 : Range fixed 818368 128 := verified_hot (by decide +kernel)

theorem page796 : Range fixed 817472 1024 :=
  (((interval817472.append interval817600).append (interval817728.append interval817856)).append ((interval817984.append interval818112).append (interval818240.append interval818368)))

end Sic4.Anchor.Replay.GraphTrace
