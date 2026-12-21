import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 200001 through 201024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval200000 : Range fixed 200000 128 := verified_hot (by decide +kernel)
private theorem interval200128 : Range fixed 200128 128 := verified_hot (by decide +kernel)
private theorem interval200256 : Range fixed 200256 128 := verified_hot (by decide +kernel)
private theorem interval200384 : Range fixed 200384 128 := verified_hot (by decide +kernel)
private theorem interval200512 : Range fixed 200512 128 := verified_hot (by decide +kernel)
private theorem interval200640 : Range fixed 200640 128 := verified_hot (by decide +kernel)
private theorem interval200768 : Range fixed 200768 128 := verified_hot (by decide +kernel)
private theorem interval200896 : Range fixed 200896 128 := verified_hot (by decide +kernel)

theorem page193 : Range fixed 200000 1024 :=
  (((interval200000.append interval200128).append (interval200256.append interval200384)).append ((interval200512.append interval200640).append (interval200768.append interval200896)))

end Sic4.Anchor.Replay.GraphTrace
