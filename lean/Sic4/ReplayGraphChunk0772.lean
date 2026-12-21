import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 792897 through 793920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval792896 : Range fixed 792896 128 := verified_hot (by decide +kernel)
private theorem interval793024 : Range fixed 793024 128 := verified_hot (by decide +kernel)
private theorem interval793152 : Range fixed 793152 128 := verified_hot (by decide +kernel)
private theorem interval793280 : Range fixed 793280 128 := verified_hot (by decide +kernel)
private theorem interval793408 : Range fixed 793408 128 := verified_hot (by decide +kernel)
private theorem interval793536 : Range fixed 793536 128 := verified_hot (by decide +kernel)
private theorem interval793664 : Range fixed 793664 128 := verified_hot (by decide +kernel)
private theorem interval793792 : Range fixed 793792 128 := verified_hot (by decide +kernel)

theorem page772 : Range fixed 792896 1024 :=
  (((interval792896.append interval793024).append (interval793152.append interval793280)).append ((interval793408.append interval793536).append (interval793664.append interval793792)))

end Sic4.Anchor.Replay.GraphTrace
