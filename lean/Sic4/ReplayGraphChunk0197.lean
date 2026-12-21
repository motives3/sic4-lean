import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 204097 through 205120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval204096 : Range fixed 204096 128 := verified_hot (by decide +kernel)
private theorem interval204224 : Range fixed 204224 128 := verified_hot (by decide +kernel)
private theorem interval204352 : Range fixed 204352 128 := verified_hot (by decide +kernel)
private theorem interval204480 : Range fixed 204480 128 := verified_hot (by decide +kernel)
private theorem interval204608 : Range fixed 204608 128 := verified_hot (by decide +kernel)
private theorem interval204736 : Range fixed 204736 128 := verified_hot (by decide +kernel)
private theorem interval204864 : Range fixed 204864 128 := verified_hot (by decide +kernel)
private theorem interval204992 : Range fixed 204992 128 := verified_hot (by decide +kernel)

theorem page197 : Range fixed 204096 1024 :=
  (((interval204096.append interval204224).append (interval204352.append interval204480)).append ((interval204608.append interval204736).append (interval204864.append interval204992)))

end Sic4.Anchor.Replay.GraphTrace
