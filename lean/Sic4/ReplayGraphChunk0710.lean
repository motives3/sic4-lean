import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 729409 through 730432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval729408 : Range fixed 729408 128 := verified_hot (by decide +kernel)
private theorem interval729536 : Range fixed 729536 128 := verified_hot (by decide +kernel)
private theorem interval729664 : Range fixed 729664 128 := verified_hot (by decide +kernel)
private theorem interval729792 : Range fixed 729792 128 := verified_hot (by decide +kernel)
private theorem interval729920 : Range fixed 729920 128 := verified_hot (by decide +kernel)
private theorem interval730048 : Range fixed 730048 128 := verified_hot (by decide +kernel)
private theorem interval730176 : Range fixed 730176 128 := verified_hot (by decide +kernel)
private theorem interval730304 : Range fixed 730304 128 := verified_hot (by decide +kernel)

theorem page710 : Range fixed 729408 1024 :=
  (((interval729408.append interval729536).append (interval729664.append interval729792)).append ((interval729920.append interval730048).append (interval730176.append interval730304)))

end Sic4.Anchor.Replay.GraphTrace
