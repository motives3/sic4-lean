import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 42305 through 43328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval42304 : Range fixed 42304 128 := verified_hot (by decide +kernel)
private theorem interval42432 : Range fixed 42432 128 := verified_hot (by decide +kernel)
private theorem interval42560 : Range fixed 42560 128 := verified_hot (by decide +kernel)
private theorem interval42688 : Range fixed 42688 128 := verified_hot (by decide +kernel)
private theorem interval42816 : Range fixed 42816 128 := verified_hot (by decide +kernel)
private theorem interval42944 : Range fixed 42944 128 := verified_hot (by decide +kernel)
private theorem interval43072 : Range fixed 43072 128 := verified_hot (by decide +kernel)
private theorem interval43200 : Range fixed 43200 128 := verified_hot (by decide +kernel)

theorem page39 : Range fixed 42304 1024 :=
  (((interval42304.append interval42432).append (interval42560.append interval42688)).append ((interval42816.append interval42944).append (interval43072.append interval43200)))

end Sic4.Anchor.Replay.GraphTrace
