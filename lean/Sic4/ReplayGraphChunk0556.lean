import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 571713 through 572736. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval571712 : Range fixed 571712 128 := verified_hot (by decide +kernel)
private theorem interval571840 : Range fixed 571840 128 := verified_hot (by decide +kernel)
private theorem interval571968 : Range fixed 571968 128 := verified_hot (by decide +kernel)
private theorem interval572096 : Range fixed 572096 128 := verified_hot (by decide +kernel)
private theorem interval572224 : Range fixed 572224 128 := verified_hot (by decide +kernel)
private theorem interval572352 : Range fixed 572352 128 := verified_hot (by decide +kernel)
private theorem interval572480 : Range fixed 572480 128 := verified_hot (by decide +kernel)
private theorem interval572608 : Range fixed 572608 128 := verified_hot (by decide +kernel)

theorem page556 : Range fixed 571712 1024 :=
  (((interval571712.append interval571840).append (interval571968.append interval572096)).append ((interval572224.append interval572352).append (interval572480.append interval572608)))

end Sic4.Anchor.Replay.GraphTrace
