import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 661825 through 662848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval661824 : Range fixed 661824 128 := verified_hot (by decide +kernel)
private theorem interval661952 : Range fixed 661952 128 := verified_hot (by decide +kernel)
private theorem interval662080 : Range fixed 662080 128 := verified_hot (by decide +kernel)
private theorem interval662208 : Range fixed 662208 128 := verified_hot (by decide +kernel)
private theorem interval662336 : Range fixed 662336 128 := verified_hot (by decide +kernel)
private theorem interval662464 : Range fixed 662464 128 := verified_hot (by decide +kernel)
private theorem interval662592 : Range fixed 662592 128 := verified_hot (by decide +kernel)
private theorem interval662720 : Range fixed 662720 128 := verified_hot (by decide +kernel)

theorem page644 : Range fixed 661824 1024 :=
  (((interval661824.append interval661952).append (interval662080.append interval662208)).append ((interval662336.append interval662464).append (interval662592.append interval662720)))

end Sic4.Anchor.Replay.GraphTrace
