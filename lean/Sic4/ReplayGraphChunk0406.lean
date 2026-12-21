import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 418113 through 419136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval418112 : Range fixed 418112 128 := verified_hot (by decide +kernel)
private theorem interval418240 : Range fixed 418240 128 := verified_hot (by decide +kernel)
private theorem interval418368 : Range fixed 418368 128 := verified_hot (by decide +kernel)
private theorem interval418496 : Range fixed 418496 128 := verified_hot (by decide +kernel)
private theorem interval418624 : Range fixed 418624 128 := verified_hot (by decide +kernel)
private theorem interval418752 : Range fixed 418752 128 := verified_hot (by decide +kernel)
private theorem interval418880 : Range fixed 418880 128 := verified_hot (by decide +kernel)
private theorem interval419008 : Range fixed 419008 128 := verified_hot (by decide +kernel)

theorem page406 : Range fixed 418112 1024 :=
  (((interval418112.append interval418240).append (interval418368.append interval418496)).append ((interval418624.append interval418752).append (interval418880.append interval419008)))

end Sic4.Anchor.Replay.GraphTrace
