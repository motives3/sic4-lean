import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 736577 through 737600. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval736576 : Range fixed 736576 128 := verified_hot (by decide +kernel)
private theorem interval736704 : Range fixed 736704 128 := verified_hot (by decide +kernel)
private theorem interval736832 : Range fixed 736832 128 := verified_hot (by decide +kernel)
private theorem interval736960 : Range fixed 736960 128 := verified_hot (by decide +kernel)
private theorem interval737088 : Range fixed 737088 128 := verified_hot (by decide +kernel)
private theorem interval737216 : Range fixed 737216 128 := verified_hot (by decide +kernel)
private theorem interval737344 : Range fixed 737344 128 := verified_hot (by decide +kernel)
private theorem interval737472 : Range fixed 737472 128 := verified_hot (by decide +kernel)

theorem page717 : Range fixed 736576 1024 :=
  (((interval736576.append interval736704).append (interval736832.append interval736960)).append ((interval737088.append interval737216).append (interval737344.append interval737472)))

end Sic4.Anchor.Replay.GraphTrace
