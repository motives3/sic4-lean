import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 257345 through 258368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval257344 : Range fixed 257344 128 := verified_hot (by decide +kernel)
private theorem interval257472 : Range fixed 257472 128 := verified_hot (by decide +kernel)
private theorem interval257600 : Range fixed 257600 128 := verified_hot (by decide +kernel)
private theorem interval257728 : Range fixed 257728 128 := verified_hot (by decide +kernel)
private theorem interval257856 : Range fixed 257856 128 := verified_hot (by decide +kernel)
private theorem interval257984 : Range fixed 257984 128 := verified_hot (by decide +kernel)
private theorem interval258112 : Range fixed 258112 128 := verified_hot (by decide +kernel)
private theorem interval258240 : Range fixed 258240 128 := verified_hot (by decide +kernel)

theorem page249 : Range fixed 257344 1024 :=
  (((interval257344.append interval257472).append (interval257600.append interval257728)).append ((interval257856.append interval257984).append (interval258112.append interval258240)))

end Sic4.Anchor.Replay.GraphTrace
