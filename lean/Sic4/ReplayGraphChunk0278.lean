import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 287041 through 288064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval287040 : Range fixed 287040 128 := verified_hot (by decide +kernel)
private theorem interval287168 : Range fixed 287168 128 := verified_hot (by decide +kernel)
private theorem interval287296 : Range fixed 287296 128 := verified_hot (by decide +kernel)
private theorem interval287424 : Range fixed 287424 128 := verified_hot (by decide +kernel)
private theorem interval287552 : Range fixed 287552 128 := verified_hot (by decide +kernel)
private theorem interval287680 : Range fixed 287680 128 := verified_hot (by decide +kernel)
private theorem interval287808 : Range fixed 287808 128 := verified_hot (by decide +kernel)
private theorem interval287936 : Range fixed 287936 128 := verified_hot (by decide +kernel)

theorem page278 : Range fixed 287040 1024 :=
  (((interval287040.append interval287168).append (interval287296.append interval287424)).append ((interval287552.append interval287680).append (interval287808.append interval287936)))

end Sic4.Anchor.Replay.GraphTrace
