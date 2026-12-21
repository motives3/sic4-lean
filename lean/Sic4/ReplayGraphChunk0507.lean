import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 521537 through 522560. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval521536 : Range fixed 521536 128 := verified_hot (by decide +kernel)
private theorem interval521664 : Range fixed 521664 128 := verified_hot (by decide +kernel)
private theorem interval521792 : Range fixed 521792 128 := verified_hot (by decide +kernel)
private theorem interval521920 : Range fixed 521920 128 := verified_hot (by decide +kernel)
private theorem interval522048 : Range fixed 522048 128 := verified_hot (by decide +kernel)
private theorem interval522176 : Range fixed 522176 128 := verified_hot (by decide +kernel)
private theorem interval522304 : Range fixed 522304 128 := verified_hot (by decide +kernel)
private theorem interval522432 : Range fixed 522432 128 := verified_hot (by decide +kernel)

theorem page507 : Range fixed 521536 1024 :=
  (((interval521536.append interval521664).append (interval521792.append interval521920)).append ((interval522048.append interval522176).append (interval522304.append interval522432)))

end Sic4.Anchor.Replay.GraphTrace
