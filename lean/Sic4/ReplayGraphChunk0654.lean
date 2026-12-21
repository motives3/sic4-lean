import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 672065 through 673088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval672064 : Range fixed 672064 128 := verified_hot (by decide +kernel)
private theorem interval672192 : Range fixed 672192 128 := verified_hot (by decide +kernel)
private theorem interval672320 : Range fixed 672320 128 := verified_hot (by decide +kernel)
private theorem interval672448 : Range fixed 672448 128 := verified_hot (by decide +kernel)
private theorem interval672576 : Range fixed 672576 128 := verified_hot (by decide +kernel)
private theorem interval672704 : Range fixed 672704 128 := verified_hot (by decide +kernel)
private theorem interval672832 : Range fixed 672832 128 := verified_hot (by decide +kernel)
private theorem interval672960 : Range fixed 672960 128 := verified_hot (by decide +kernel)

theorem page654 : Range fixed 672064 1024 :=
  (((interval672064.append interval672192).append (interval672320.append interval672448)).append ((interval672576.append interval672704).append (interval672832.append interval672960)))

end Sic4.Anchor.Replay.GraphTrace
