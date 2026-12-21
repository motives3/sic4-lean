import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 489793 through 490816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval489792 : Range fixed 489792 128 := verified_hot (by decide +kernel)
private theorem interval489920 : Range fixed 489920 128 := verified_hot (by decide +kernel)
private theorem interval490048 : Range fixed 490048 128 := verified_hot (by decide +kernel)
private theorem interval490176 : Range fixed 490176 128 := verified_hot (by decide +kernel)
private theorem interval490304 : Range fixed 490304 128 := verified_hot (by decide +kernel)
private theorem interval490432 : Range fixed 490432 128 := verified_hot (by decide +kernel)
private theorem interval490560 : Range fixed 490560 128 := verified_hot (by decide +kernel)
private theorem interval490688 : Range fixed 490688 128 := verified_hot (by decide +kernel)

theorem page476 : Range fixed 489792 1024 :=
  (((interval489792.append interval489920).append (interval490048.append interval490176)).append ((interval490304.append interval490432).append (interval490560.append interval490688)))

end Sic4.Anchor.Replay.GraphTrace
