import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1018177 through 1019200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1018176 : Range fixed 1018176 128 := verified_hot (by decide +kernel)
private theorem interval1018304 : Range fixed 1018304 128 := verified_hot (by decide +kernel)
private theorem interval1018432 : Range fixed 1018432 128 := verified_hot (by decide +kernel)
private theorem interval1018560 : Range fixed 1018560 128 := verified_hot (by decide +kernel)
private theorem interval1018688 : Range fixed 1018688 128 := verified_hot (by decide +kernel)
private theorem interval1018816 : Range fixed 1018816 128 := verified_hot (by decide +kernel)
private theorem interval1018944 : Range fixed 1018944 128 := verified_hot (by decide +kernel)
private theorem interval1019072 : Range fixed 1019072 128 := verified_hot (by decide +kernel)

theorem page992 : Range fixed 1018176 1024 :=
  (((interval1018176.append interval1018304).append (interval1018432.append interval1018560)).append ((interval1018688.append interval1018816).append (interval1018944.append interval1019072)))

end Sic4.Anchor.Replay.GraphTrace
