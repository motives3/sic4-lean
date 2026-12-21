import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 896321 through 897344. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval896320 : Range fixed 896320 128 := verified_hot (by decide +kernel)
private theorem interval896448 : Range fixed 896448 128 := verified_hot (by decide +kernel)
private theorem interval896576 : Range fixed 896576 128 := verified_hot (by decide +kernel)
private theorem interval896704 : Range fixed 896704 128 := verified_hot (by decide +kernel)
private theorem interval896832 : Range fixed 896832 128 := verified_hot (by decide +kernel)
private theorem interval896960 : Range fixed 896960 128 := verified_hot (by decide +kernel)
private theorem interval897088 : Range fixed 897088 128 := verified_hot (by decide +kernel)
private theorem interval897216 : Range fixed 897216 128 := verified_hot (by decide +kernel)

theorem page873 : Range fixed 896320 1024 :=
  (((interval896320.append interval896448).append (interval896576.append interval896704)).append ((interval896832.append interval896960).append (interval897088.append interval897216)))

end Sic4.Anchor.Replay.GraphTrace
