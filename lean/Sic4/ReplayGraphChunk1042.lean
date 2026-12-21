import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1069377 through 1070400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1069376 : Range fixed 1069376 128 := verified_hot (by decide +kernel)
private theorem interval1069504 : Range fixed 1069504 128 := verified_hot (by decide +kernel)
private theorem interval1069632 : Range fixed 1069632 128 := verified_hot (by decide +kernel)
private theorem interval1069760 : Range fixed 1069760 128 := verified_hot (by decide +kernel)
private theorem interval1069888 : Range fixed 1069888 128 := verified_hot (by decide +kernel)
private theorem interval1070016 : Range fixed 1070016 128 := verified_hot (by decide +kernel)
private theorem interval1070144 : Range fixed 1070144 128 := verified_hot (by decide +kernel)
private theorem interval1070272 : Range fixed 1070272 128 := verified_hot (by decide +kernel)

theorem page1042 : Range fixed 1069376 1024 :=
  (((interval1069376.append interval1069504).append (interval1069632.append interval1069760)).append ((interval1069888.append interval1070016).append (interval1070144.append interval1070272)))

end Sic4.Anchor.Replay.GraphTrace
