import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 250177 through 251200. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval250176 : Range fixed 250176 128 := verified_hot (by decide +kernel)
private theorem interval250304 : Range fixed 250304 128 := verified_hot (by decide +kernel)
private theorem interval250432 : Range fixed 250432 128 := verified_hot (by decide +kernel)
private theorem interval250560 : Range fixed 250560 128 := verified_hot (by decide +kernel)
private theorem interval250688 : Range fixed 250688 128 := verified_hot (by decide +kernel)
private theorem interval250816 : Range fixed 250816 128 := verified_hot (by decide +kernel)
private theorem interval250944 : Range fixed 250944 128 := verified_hot (by decide +kernel)
private theorem interval251072 : Range fixed 251072 128 := verified_hot (by decide +kernel)

theorem page242 : Range fixed 250176 1024 :=
  (((interval250176.append interval250304).append (interval250432.append interval250560)).append ((interval250688.append interval250816).append (interval250944.append interval251072)))

end Sic4.Anchor.Replay.GraphTrace
