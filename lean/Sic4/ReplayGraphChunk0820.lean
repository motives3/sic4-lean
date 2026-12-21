import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 842049 through 843072. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval842048 : Range fixed 842048 128 := verified_hot (by decide +kernel)
private theorem interval842176 : Range fixed 842176 128 := verified_hot (by decide +kernel)
private theorem interval842304 : Range fixed 842304 128 := verified_hot (by decide +kernel)
private theorem interval842432 : Range fixed 842432 128 := verified_hot (by decide +kernel)
private theorem interval842560 : Range fixed 842560 128 := verified_hot (by decide +kernel)
private theorem interval842688 : Range fixed 842688 128 := verified_hot (by decide +kernel)
private theorem interval842816 : Range fixed 842816 128 := verified_hot (by decide +kernel)
private theorem interval842944 : Range fixed 842944 128 := verified_hot (by decide +kernel)

theorem page820 : Range fixed 842048 1024 :=
  (((interval842048.append interval842176).append (interval842304.append interval842432)).append ((interval842560.append interval842688).append (interval842816.append interval842944)))

end Sic4.Anchor.Replay.GraphTrace
