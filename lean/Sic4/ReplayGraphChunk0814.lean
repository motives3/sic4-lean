import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 835905 through 836928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval835904 : Range fixed 835904 128 := verified_hot (by decide +kernel)
private theorem interval836032 : Range fixed 836032 128 := verified_hot (by decide +kernel)
private theorem interval836160 : Range fixed 836160 128 := verified_hot (by decide +kernel)
private theorem interval836288 : Range fixed 836288 128 := verified_hot (by decide +kernel)
private theorem interval836416 : Range fixed 836416 128 := verified_hot (by decide +kernel)
private theorem interval836544 : Range fixed 836544 128 := verified_hot (by decide +kernel)
private theorem interval836672 : Range fixed 836672 128 := verified_hot (by decide +kernel)
private theorem interval836800 : Range fixed 836800 128 := verified_hot (by decide +kernel)

theorem page814 : Range fixed 835904 1024 :=
  (((interval835904.append interval836032).append (interval836160.append interval836288)).append ((interval836416.append interval836544).append (interval836672.append interval836800)))

end Sic4.Anchor.Replay.GraphTrace
