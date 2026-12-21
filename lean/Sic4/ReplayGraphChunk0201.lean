import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 208193 through 209216. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval208192 : Range fixed 208192 128 := verified_hot (by decide +kernel)
private theorem interval208320 : Range fixed 208320 128 := verified_hot (by decide +kernel)
private theorem interval208448 : Range fixed 208448 128 := verified_hot (by decide +kernel)
private theorem interval208576 : Range fixed 208576 128 := verified_hot (by decide +kernel)
private theorem interval208704 : Range fixed 208704 128 := verified_hot (by decide +kernel)
private theorem interval208832 : Range fixed 208832 128 := verified_hot (by decide +kernel)
private theorem interval208960 : Range fixed 208960 128 := verified_hot (by decide +kernel)
private theorem interval209088 : Range fixed 209088 128 := verified_hot (by decide +kernel)

theorem page201 : Range fixed 208192 1024 :=
  (((interval208192.append interval208320).append (interval208448.append interval208576)).append ((interval208704.append interval208832).append (interval208960.append interval209088)))

end Sic4.Anchor.Replay.GraphTrace
