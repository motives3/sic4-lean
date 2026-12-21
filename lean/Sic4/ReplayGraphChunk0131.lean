import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 136513 through 137536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval136512 : Range fixed 136512 128 := verified_hot (by decide +kernel)
private theorem interval136640 : Range fixed 136640 128 := verified_hot (by decide +kernel)
private theorem interval136768 : Range fixed 136768 128 := verified_hot (by decide +kernel)
private theorem interval136896 : Range fixed 136896 128 := verified_hot (by decide +kernel)
private theorem interval137024 : Range fixed 137024 128 := verified_hot (by decide +kernel)
private theorem interval137152 : Range fixed 137152 128 := verified_hot (by decide +kernel)
private theorem interval137280 : Range fixed 137280 128 := verified_hot (by decide +kernel)
private theorem interval137408 : Range fixed 137408 128 := verified_hot (by decide +kernel)

theorem page131 : Range fixed 136512 1024 :=
  (((interval136512.append interval136640).append (interval136768.append interval136896)).append ((interval137024.append interval137152).append (interval137280.append interval137408)))

end Sic4.Anchor.Replay.GraphTrace
