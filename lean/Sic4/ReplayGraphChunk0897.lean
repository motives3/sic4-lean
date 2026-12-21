import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 920897 through 921920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval920896 : Range fixed 920896 128 := verified_hot (by decide +kernel)
private theorem interval921024 : Range fixed 921024 128 := verified_hot (by decide +kernel)
private theorem interval921152 : Range fixed 921152 128 := verified_hot (by decide +kernel)
private theorem interval921280 : Range fixed 921280 128 := verified_hot (by decide +kernel)
private theorem interval921408 : Range fixed 921408 128 := verified_hot (by decide +kernel)
private theorem interval921536 : Range fixed 921536 128 := verified_hot (by decide +kernel)
private theorem interval921664 : Range fixed 921664 128 := verified_hot (by decide +kernel)
private theorem interval921792 : Range fixed 921792 128 := verified_hot (by decide +kernel)

theorem page897 : Range fixed 920896 1024 :=
  (((interval920896.append interval921024).append (interval921152.append interval921280)).append ((interval921408.append interval921536).append (interval921664.append interval921792)))

end Sic4.Anchor.Replay.GraphTrace
