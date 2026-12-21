import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 7489 through 8512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval7488 : Range fixed 7488 128 := verified_hot (by decide +kernel)
private theorem interval7616 : Range fixed 7616 128 := verified_hot (by decide +kernel)
private theorem interval7744 : Range fixed 7744 128 := verified_hot (by decide +kernel)
private theorem interval7872 : Range fixed 7872 128 := verified_hot (by decide +kernel)
private theorem interval8000 : Range fixed 8000 128 := verified_hot (by decide +kernel)
private theorem interval8128 : Range fixed 8128 128 := verified_hot (by decide +kernel)
private theorem interval8256 : Range fixed 8256 128 := verified_hot (by decide +kernel)
private theorem interval8384 : Range fixed 8384 128 := verified_hot (by decide +kernel)

theorem page5 : Range fixed 7488 1024 :=
  (((interval7488.append interval7616).append (interval7744.append interval7872)).append ((interval8000.append interval8128).append (interval8256.append interval8384)))

end Sic4.Anchor.Replay.GraphTrace
