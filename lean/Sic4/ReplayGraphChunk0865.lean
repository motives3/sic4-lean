import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 888129 through 889152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval888128 : Range fixed 888128 128 := verified_hot (by decide +kernel)
private theorem interval888256 : Range fixed 888256 128 := verified_hot (by decide +kernel)
private theorem interval888384 : Range fixed 888384 128 := verified_hot (by decide +kernel)
private theorem interval888512 : Range fixed 888512 128 := verified_hot (by decide +kernel)
private theorem interval888640 : Range fixed 888640 128 := verified_hot (by decide +kernel)
private theorem interval888768 : Range fixed 888768 128 := verified_hot (by decide +kernel)
private theorem interval888896 : Range fixed 888896 128 := verified_hot (by decide +kernel)
private theorem interval889024 : Range fixed 889024 128 := verified_hot (by decide +kernel)

theorem page865 : Range fixed 888128 1024 :=
  (((interval888128.append interval888256).append (interval888384.append interval888512)).append ((interval888640.append interval888768).append (interval888896.append interval889024)))

end Sic4.Anchor.Replay.GraphTrace
