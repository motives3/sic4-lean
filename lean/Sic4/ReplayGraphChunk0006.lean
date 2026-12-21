import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 8513 through 9536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval8512 : Range fixed 8512 128 := verified_hot (by decide +kernel)
private theorem interval8640 : Range fixed 8640 128 := verified_hot (by decide +kernel)
private theorem interval8768 : Range fixed 8768 128 := verified_hot (by decide +kernel)
private theorem interval8896 : Range fixed 8896 128 := verified_hot (by decide +kernel)
private theorem interval9024 : Range fixed 9024 128 := verified_hot (by decide +kernel)
private theorem interval9152 : Range fixed 9152 128 := verified_hot (by decide +kernel)
private theorem interval9280 : Range fixed 9280 128 := verified_hot (by decide +kernel)
private theorem interval9408 : Range fixed 9408 128 := verified_hot (by decide +kernel)

theorem page6 : Range fixed 8512 1024 :=
  (((interval8512.append interval8640).append (interval8768.append interval8896)).append ((interval9024.append interval9152).append (interval9280.append interval9408)))

end Sic4.Anchor.Replay.GraphTrace
