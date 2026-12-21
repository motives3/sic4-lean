import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 868673 through 869696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval868672 : Range fixed 868672 128 := verified_hot (by decide +kernel)
private theorem interval868800 : Range fixed 868800 128 := verified_hot (by decide +kernel)
private theorem interval868928 : Range fixed 868928 128 := verified_hot (by decide +kernel)
private theorem interval869056 : Range fixed 869056 128 := verified_hot (by decide +kernel)
private theorem interval869184 : Range fixed 869184 128 := verified_hot (by decide +kernel)
private theorem interval869312 : Range fixed 869312 128 := verified_hot (by decide +kernel)
private theorem interval869440 : Range fixed 869440 128 := verified_hot (by decide +kernel)
private theorem interval869568 : Range fixed 869568 128 := verified_hot (by decide +kernel)

theorem page846 : Range fixed 868672 1024 :=
  (((interval868672.append interval868800).append (interval868928.append interval869056)).append ((interval869184.append interval869312).append (interval869440.append interval869568)))

end Sic4.Anchor.Replay.GraphTrace
