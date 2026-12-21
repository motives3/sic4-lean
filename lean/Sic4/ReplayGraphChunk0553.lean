import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 568641 through 569664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval568640 : Range fixed 568640 128 := verified_hot (by decide +kernel)
private theorem interval568768 : Range fixed 568768 128 := verified_hot (by decide +kernel)
private theorem interval568896 : Range fixed 568896 128 := verified_hot (by decide +kernel)
private theorem interval569024 : Range fixed 569024 128 := verified_hot (by decide +kernel)
private theorem interval569152 : Range fixed 569152 128 := verified_hot (by decide +kernel)
private theorem interval569280 : Range fixed 569280 128 := verified_hot (by decide +kernel)
private theorem interval569408 : Range fixed 569408 128 := verified_hot (by decide +kernel)
private theorem interval569536 : Range fixed 569536 128 := verified_hot (by decide +kernel)

theorem page553 : Range fixed 568640 1024 :=
  (((interval568640.append interval568768).append (interval568896.append interval569024)).append ((interval569152.append interval569280).append (interval569408.append interval569536)))

end Sic4.Anchor.Replay.GraphTrace
