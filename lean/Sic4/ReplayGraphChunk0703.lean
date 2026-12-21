import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 722241 through 723264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval722240 : Range fixed 722240 128 := verified_hot (by decide +kernel)
private theorem interval722368 : Range fixed 722368 128 := verified_hot (by decide +kernel)
private theorem interval722496 : Range fixed 722496 128 := verified_hot (by decide +kernel)
private theorem interval722624 : Range fixed 722624 128 := verified_hot (by decide +kernel)
private theorem interval722752 : Range fixed 722752 128 := verified_hot (by decide +kernel)
private theorem interval722880 : Range fixed 722880 128 := verified_hot (by decide +kernel)
private theorem interval723008 : Range fixed 723008 128 := verified_hot (by decide +kernel)
private theorem interval723136 : Range fixed 723136 128 := verified_hot (by decide +kernel)

theorem page703 : Range fixed 722240 1024 :=
  (((interval722240.append interval722368).append (interval722496.append interval722624)).append ((interval722752.append interval722880).append (interval723008.append interval723136)))

end Sic4.Anchor.Replay.GraphTrace
