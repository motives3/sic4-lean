import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 335169 through 336192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval335168 : Range fixed 335168 128 := verified_hot (by decide +kernel)
private theorem interval335296 : Range fixed 335296 128 := verified_hot (by decide +kernel)
private theorem interval335424 : Range fixed 335424 128 := verified_hot (by decide +kernel)
private theorem interval335552 : Range fixed 335552 128 := verified_hot (by decide +kernel)
private theorem interval335680 : Range fixed 335680 128 := verified_hot (by decide +kernel)
private theorem interval335808 : Range fixed 335808 128 := verified_hot (by decide +kernel)
private theorem interval335936 : Range fixed 335936 128 := verified_hot (by decide +kernel)
private theorem interval336064 : Range fixed 336064 128 := verified_hot (by decide +kernel)

theorem page325 : Range fixed 335168 1024 :=
  (((interval335168.append interval335296).append (interval335424.append interval335552)).append ((interval335680.append interval335808).append (interval335936.append interval336064)))

end Sic4.Anchor.Replay.GraphTrace
