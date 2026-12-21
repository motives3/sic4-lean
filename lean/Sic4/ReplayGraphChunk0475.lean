import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 488769 through 489792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval488768 : Range fixed 488768 128 := verified_hot (by decide +kernel)
private theorem interval488896 : Range fixed 488896 128 := verified_hot (by decide +kernel)
private theorem interval489024 : Range fixed 489024 128 := verified_hot (by decide +kernel)
private theorem interval489152 : Range fixed 489152 128 := verified_hot (by decide +kernel)
private theorem interval489280 : Range fixed 489280 128 := verified_hot (by decide +kernel)
private theorem interval489408 : Range fixed 489408 128 := verified_hot (by decide +kernel)
private theorem interval489536 : Range fixed 489536 128 := verified_hot (by decide +kernel)
private theorem interval489664 : Range fixed 489664 128 := verified_hot (by decide +kernel)

theorem page475 : Range fixed 488768 1024 :=
  (((interval488768.append interval488896).append (interval489024.append interval489152)).append ((interval489280.append interval489408).append (interval489536.append interval489664)))

end Sic4.Anchor.Replay.GraphTrace
