import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 205121 through 206144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval205120 : Range fixed 205120 128 := verified_hot (by decide +kernel)
private theorem interval205248 : Range fixed 205248 128 := verified_hot (by decide +kernel)
private theorem interval205376 : Range fixed 205376 128 := verified_hot (by decide +kernel)
private theorem interval205504 : Range fixed 205504 128 := verified_hot (by decide +kernel)
private theorem interval205632 : Range fixed 205632 128 := verified_hot (by decide +kernel)
private theorem interval205760 : Range fixed 205760 128 := verified_hot (by decide +kernel)
private theorem interval205888 : Range fixed 205888 128 := verified_hot (by decide +kernel)
private theorem interval206016 : Range fixed 206016 128 := verified_hot (by decide +kernel)

theorem page198 : Range fixed 205120 1024 :=
  (((interval205120.append interval205248).append (interval205376.append interval205504)).append ((interval205632.append interval205760).append (interval205888.append interval206016)))

end Sic4.Anchor.Replay.GraphTrace
