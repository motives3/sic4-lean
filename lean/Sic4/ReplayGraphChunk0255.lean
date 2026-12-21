import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 263489 through 264512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval263488 : Range fixed 263488 128 := verified_hot (by decide +kernel)
private theorem interval263616 : Range fixed 263616 128 := verified_hot (by decide +kernel)
private theorem interval263744 : Range fixed 263744 128 := verified_hot (by decide +kernel)
private theorem interval263872 : Range fixed 263872 128 := verified_hot (by decide +kernel)
private theorem interval264000 : Range fixed 264000 128 := verified_hot (by decide +kernel)
private theorem interval264128 : Range fixed 264128 128 := verified_hot (by decide +kernel)
private theorem interval264256 : Range fixed 264256 128 := verified_hot (by decide +kernel)
private theorem interval264384 : Range fixed 264384 128 := verified_hot (by decide +kernel)

theorem page255 : Range fixed 263488 1024 :=
  (((interval263488.append interval263616).append (interval263744.append interval263872)).append ((interval264000.append interval264128).append (interval264256.append interval264384)))

end Sic4.Anchor.Replay.GraphTrace
