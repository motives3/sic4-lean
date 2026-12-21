import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 280897 through 281920. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval280896 : Range fixed 280896 128 := verified_hot (by decide +kernel)
private theorem interval281024 : Range fixed 281024 128 := verified_hot (by decide +kernel)
private theorem interval281152 : Range fixed 281152 128 := verified_hot (by decide +kernel)
private theorem interval281280 : Range fixed 281280 128 := verified_hot (by decide +kernel)
private theorem interval281408 : Range fixed 281408 128 := verified_hot (by decide +kernel)
private theorem interval281536 : Range fixed 281536 128 := verified_hot (by decide +kernel)
private theorem interval281664 : Range fixed 281664 128 := verified_hot (by decide +kernel)
private theorem interval281792 : Range fixed 281792 128 := verified_hot (by decide +kernel)

theorem page272 : Range fixed 280896 1024 :=
  (((interval280896.append interval281024).append (interval281152.append interval281280)).append ((interval281408.append interval281536).append (interval281664.append interval281792)))

end Sic4.Anchor.Replay.GraphTrace
