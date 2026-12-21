import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 539969 through 540992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval539968 : Range fixed 539968 128 := verified_hot (by decide +kernel)
private theorem interval540096 : Range fixed 540096 128 := verified_hot (by decide +kernel)
private theorem interval540224 : Range fixed 540224 128 := verified_hot (by decide +kernel)
private theorem interval540352 : Range fixed 540352 128 := verified_hot (by decide +kernel)
private theorem interval540480 : Range fixed 540480 128 := verified_hot (by decide +kernel)
private theorem interval540608 : Range fixed 540608 128 := verified_hot (by decide +kernel)
private theorem interval540736 : Range fixed 540736 128 := verified_hot (by decide +kernel)
private theorem interval540864 : Range fixed 540864 128 := verified_hot (by decide +kernel)

theorem page525 : Range fixed 539968 1024 :=
  (((interval539968.append interval540096).append (interval540224.append interval540352)).append ((interval540480.append interval540608).append (interval540736.append interval540864)))

end Sic4.Anchor.Replay.GraphTrace
