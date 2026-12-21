import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 958785 through 959808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval958784 : Range fixed 958784 128 := verified_hot (by decide +kernel)
private theorem interval958912 : Range fixed 958912 128 := verified_hot (by decide +kernel)
private theorem interval959040 : Range fixed 959040 128 := verified_hot (by decide +kernel)
private theorem interval959168 : Range fixed 959168 128 := verified_hot (by decide +kernel)
private theorem interval959296 : Range fixed 959296 128 := verified_hot (by decide +kernel)
private theorem interval959424 : Range fixed 959424 128 := verified_hot (by decide +kernel)
private theorem interval959552 : Range fixed 959552 128 := verified_hot (by decide +kernel)
private theorem interval959680 : Range fixed 959680 128 := verified_hot (by decide +kernel)

theorem page934 : Range fixed 958784 1024 :=
  (((interval958784.append interval958912).append (interval959040.append interval959168)).append ((interval959296.append interval959424).append (interval959552.append interval959680)))

end Sic4.Anchor.Replay.GraphTrace
