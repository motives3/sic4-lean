import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 10561 through 11584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval10560 : Range fixed 10560 128 := verified_hot (by decide +kernel)
private theorem interval10688 : Range fixed 10688 128 := verified_hot (by decide +kernel)
private theorem interval10816 : Range fixed 10816 128 := verified_hot (by decide +kernel)
private theorem interval10944 : Range fixed 10944 128 := verified_hot (by decide +kernel)
private theorem interval11072 : Range fixed 11072 128 := verified_hot (by decide +kernel)
private theorem interval11200 : Range fixed 11200 128 := verified_hot (by decide +kernel)
private theorem interval11328 : Range fixed 11328 128 := verified_hot (by decide +kernel)
private theorem interval11456 : Range fixed 11456 128 := verified_hot (by decide +kernel)

theorem page8 : Range fixed 10560 1024 :=
  (((interval10560.append interval10688).append (interval10816.append interval10944)).append ((interval11072.append interval11200).append (interval11328.append interval11456)))

end Sic4.Anchor.Replay.GraphTrace
