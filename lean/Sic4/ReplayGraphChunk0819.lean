import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 841025 through 842048. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval841024 : Range fixed 841024 128 := verified_hot (by decide +kernel)
private theorem interval841152 : Range fixed 841152 128 := verified_hot (by decide +kernel)
private theorem interval841280 : Range fixed 841280 128 := verified_hot (by decide +kernel)
private theorem interval841408 : Range fixed 841408 128 := verified_hot (by decide +kernel)
private theorem interval841536 : Range fixed 841536 128 := verified_hot (by decide +kernel)
private theorem interval841664 : Range fixed 841664 128 := verified_hot (by decide +kernel)
private theorem interval841792 : Range fixed 841792 128 := verified_hot (by decide +kernel)
private theorem interval841920 : Range fixed 841920 128 := verified_hot (by decide +kernel)

theorem page819 : Range fixed 841024 1024 :=
  (((interval841024.append interval841152).append (interval841280.append interval841408)).append ((interval841536.append interval841664).append (interval841792.append interval841920)))

end Sic4.Anchor.Replay.GraphTrace
