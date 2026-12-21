import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 392513 through 393536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval392512 : Range fixed 392512 128 := verified_hot (by decide +kernel)
private theorem interval392640 : Range fixed 392640 128 := verified_hot (by decide +kernel)
private theorem interval392768 : Range fixed 392768 128 := verified_hot (by decide +kernel)
private theorem interval392896 : Range fixed 392896 128 := verified_hot (by decide +kernel)
private theorem interval393024 : Range fixed 393024 128 := verified_hot (by decide +kernel)
private theorem interval393152 : Range fixed 393152 128 := verified_hot (by decide +kernel)
private theorem interval393280 : Range fixed 393280 128 := verified_hot (by decide +kernel)
private theorem interval393408 : Range fixed 393408 128 := verified_hot (by decide +kernel)

theorem page381 : Range fixed 392512 1024 :=
  (((interval392512.append interval392640).append (interval392768.append interval392896)).append ((interval393024.append interval393152).append (interval393280.append interval393408)))

end Sic4.Anchor.Replay.GraphTrace
