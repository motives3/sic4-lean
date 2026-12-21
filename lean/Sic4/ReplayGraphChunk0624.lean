import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 641345 through 642368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval641344 : Range fixed 641344 128 := verified_hot (by decide +kernel)
private theorem interval641472 : Range fixed 641472 128 := verified_hot (by decide +kernel)
private theorem interval641600 : Range fixed 641600 128 := verified_hot (by decide +kernel)
private theorem interval641728 : Range fixed 641728 128 := verified_hot (by decide +kernel)
private theorem interval641856 : Range fixed 641856 128 := verified_hot (by decide +kernel)
private theorem interval641984 : Range fixed 641984 128 := verified_hot (by decide +kernel)
private theorem interval642112 : Range fixed 642112 128 := verified_hot (by decide +kernel)
private theorem interval642240 : Range fixed 642240 128 := verified_hot (by decide +kernel)

theorem page624 : Range fixed 641344 1024 :=
  (((interval641344.append interval641472).append (interval641600.append interval641728)).append ((interval641856.append interval641984).append (interval642112.append interval642240)))

end Sic4.Anchor.Replay.GraphTrace
