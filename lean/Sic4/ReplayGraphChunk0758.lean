import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 778561 through 779584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval778560 : Range fixed 778560 128 := verified_hot (by decide +kernel)
private theorem interval778688 : Range fixed 778688 128 := verified_hot (by decide +kernel)
private theorem interval778816 : Range fixed 778816 128 := verified_hot (by decide +kernel)
private theorem interval778944 : Range fixed 778944 128 := verified_hot (by decide +kernel)
private theorem interval779072 : Range fixed 779072 128 := verified_hot (by decide +kernel)
private theorem interval779200 : Range fixed 779200 128 := verified_hot (by decide +kernel)
private theorem interval779328 : Range fixed 779328 128 := verified_hot (by decide +kernel)
private theorem interval779456 : Range fixed 779456 128 := verified_hot (by decide +kernel)

theorem page758 : Range fixed 778560 1024 :=
  (((interval778560.append interval778688).append (interval778816.append interval778944)).append ((interval779072.append interval779200).append (interval779328.append interval779456)))

end Sic4.Anchor.Replay.GraphTrace
