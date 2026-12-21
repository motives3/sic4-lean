import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 229697 through 230720. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval229696 : Range fixed 229696 128 := verified_hot (by decide +kernel)
private theorem interval229824 : Range fixed 229824 128 := verified_hot (by decide +kernel)
private theorem interval229952 : Range fixed 229952 128 := verified_hot (by decide +kernel)
private theorem interval230080 : Range fixed 230080 128 := verified_hot (by decide +kernel)
private theorem interval230208 : Range fixed 230208 128 := verified_hot (by decide +kernel)
private theorem interval230336 : Range fixed 230336 128 := verified_hot (by decide +kernel)
private theorem interval230464 : Range fixed 230464 128 := verified_hot (by decide +kernel)
private theorem interval230592 : Range fixed 230592 128 := verified_hot (by decide +kernel)

theorem page222 : Range fixed 229696 1024 :=
  (((interval229696.append interval229824).append (interval229952.append interval230080)).append ((interval230208.append interval230336).append (interval230464.append interval230592)))

end Sic4.Anchor.Replay.GraphTrace
