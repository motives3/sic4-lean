import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 192833 through 193856. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval192832 : Range fixed 192832 128 := verified_hot (by decide +kernel)
private theorem interval192960 : Range fixed 192960 128 := verified_hot (by decide +kernel)
private theorem interval193088 : Range fixed 193088 128 := verified_hot (by decide +kernel)
private theorem interval193216 : Range fixed 193216 128 := verified_hot (by decide +kernel)
private theorem interval193344 : Range fixed 193344 128 := verified_hot (by decide +kernel)
private theorem interval193472 : Range fixed 193472 128 := verified_hot (by decide +kernel)
private theorem interval193600 : Range fixed 193600 128 := verified_hot (by decide +kernel)
private theorem interval193728 : Range fixed 193728 128 := verified_hot (by decide +kernel)

theorem page186 : Range fixed 192832 1024 :=
  (((interval192832.append interval192960).append (interval193088.append interval193216)).append ((interval193344.append interval193472).append (interval193600.append interval193728)))

end Sic4.Anchor.Replay.GraphTrace
