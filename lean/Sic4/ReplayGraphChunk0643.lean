import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 660801 through 661824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval660800 : Range fixed 660800 128 := verified_hot (by decide +kernel)
private theorem interval660928 : Range fixed 660928 128 := verified_hot (by decide +kernel)
private theorem interval661056 : Range fixed 661056 128 := verified_hot (by decide +kernel)
private theorem interval661184 : Range fixed 661184 128 := verified_hot (by decide +kernel)
private theorem interval661312 : Range fixed 661312 128 := verified_hot (by decide +kernel)
private theorem interval661440 : Range fixed 661440 128 := verified_hot (by decide +kernel)
private theorem interval661568 : Range fixed 661568 128 := verified_hot (by decide +kernel)
private theorem interval661696 : Range fixed 661696 128 := verified_hot (by decide +kernel)

theorem page643 : Range fixed 660800 1024 :=
  (((interval660800.append interval660928).append (interval661056.append interval661184)).append ((interval661312.append interval661440).append (interval661568.append interval661696)))

end Sic4.Anchor.Replay.GraphTrace
