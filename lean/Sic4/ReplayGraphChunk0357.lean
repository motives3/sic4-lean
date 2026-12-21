import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 367937 through 368960. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval367936 : Range fixed 367936 128 := verified_hot (by decide +kernel)
private theorem interval368064 : Range fixed 368064 128 := verified_hot (by decide +kernel)
private theorem interval368192 : Range fixed 368192 128 := verified_hot (by decide +kernel)
private theorem interval368320 : Range fixed 368320 128 := verified_hot (by decide +kernel)
private theorem interval368448 : Range fixed 368448 128 := verified_hot (by decide +kernel)
private theorem interval368576 : Range fixed 368576 128 := verified_hot (by decide +kernel)
private theorem interval368704 : Range fixed 368704 128 := verified_hot (by decide +kernel)
private theorem interval368832 : Range fixed 368832 128 := verified_hot (by decide +kernel)

theorem page357 : Range fixed 367936 1024 :=
  (((interval367936.append interval368064).append (interval368192.append interval368320)).append ((interval368448.append interval368576).append (interval368704.append interval368832)))

end Sic4.Anchor.Replay.GraphTrace
