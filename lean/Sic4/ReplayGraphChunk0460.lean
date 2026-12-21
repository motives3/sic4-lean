import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 473409 through 474432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval473408 : Range fixed 473408 128 := verified_hot (by decide +kernel)
private theorem interval473536 : Range fixed 473536 128 := verified_hot (by decide +kernel)
private theorem interval473664 : Range fixed 473664 128 := verified_hot (by decide +kernel)
private theorem interval473792 : Range fixed 473792 128 := verified_hot (by decide +kernel)
private theorem interval473920 : Range fixed 473920 128 := verified_hot (by decide +kernel)
private theorem interval474048 : Range fixed 474048 128 := verified_hot (by decide +kernel)
private theorem interval474176 : Range fixed 474176 128 := verified_hot (by decide +kernel)
private theorem interval474304 : Range fixed 474304 128 := verified_hot (by decide +kernel)

theorem page460 : Range fixed 473408 1024 :=
  (((interval473408.append interval473536).append (interval473664.append interval473792)).append ((interval473920.append interval474048).append (interval474176.append interval474304)))

end Sic4.Anchor.Replay.GraphTrace
