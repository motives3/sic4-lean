import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 728385 through 729408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval728384 : Range fixed 728384 128 := verified_hot (by decide +kernel)
private theorem interval728512 : Range fixed 728512 128 := verified_hot (by decide +kernel)
private theorem interval728640 : Range fixed 728640 128 := verified_hot (by decide +kernel)
private theorem interval728768 : Range fixed 728768 128 := verified_hot (by decide +kernel)
private theorem interval728896 : Range fixed 728896 128 := verified_hot (by decide +kernel)
private theorem interval729024 : Range fixed 729024 128 := verified_hot (by decide +kernel)
private theorem interval729152 : Range fixed 729152 128 := verified_hot (by decide +kernel)
private theorem interval729280 : Range fixed 729280 128 := verified_hot (by decide +kernel)

theorem page709 : Range fixed 728384 1024 :=
  (((interval728384.append interval728512).append (interval728640.append interval728768)).append ((interval728896.append interval729024).append (interval729152.append interval729280)))

end Sic4.Anchor.Replay.GraphTrace
