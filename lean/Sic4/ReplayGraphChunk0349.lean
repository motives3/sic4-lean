import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 359745 through 360768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval359744 : Range fixed 359744 128 := verified_hot (by decide +kernel)
private theorem interval359872 : Range fixed 359872 128 := verified_hot (by decide +kernel)
private theorem interval360000 : Range fixed 360000 128 := verified_hot (by decide +kernel)
private theorem interval360128 : Range fixed 360128 128 := verified_hot (by decide +kernel)
private theorem interval360256 : Range fixed 360256 128 := verified_hot (by decide +kernel)
private theorem interval360384 : Range fixed 360384 128 := verified_hot (by decide +kernel)
private theorem interval360512 : Range fixed 360512 128 := verified_hot (by decide +kernel)
private theorem interval360640 : Range fixed 360640 128 := verified_hot (by decide +kernel)

theorem page349 : Range fixed 359744 1024 :=
  (((interval359744.append interval359872).append (interval360000.append interval360128)).append ((interval360256.append interval360384).append (interval360512.append interval360640)))

end Sic4.Anchor.Replay.GraphTrace
