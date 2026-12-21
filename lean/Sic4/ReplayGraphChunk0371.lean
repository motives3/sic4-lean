import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 382273 through 383296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval382272 : Range fixed 382272 128 := verified_hot (by decide +kernel)
private theorem interval382400 : Range fixed 382400 128 := verified_hot (by decide +kernel)
private theorem interval382528 : Range fixed 382528 128 := verified_hot (by decide +kernel)
private theorem interval382656 : Range fixed 382656 128 := verified_hot (by decide +kernel)
private theorem interval382784 : Range fixed 382784 128 := verified_hot (by decide +kernel)
private theorem interval382912 : Range fixed 382912 128 := verified_hot (by decide +kernel)
private theorem interval383040 : Range fixed 383040 128 := verified_hot (by decide +kernel)
private theorem interval383168 : Range fixed 383168 128 := verified_hot (by decide +kernel)

theorem page371 : Range fixed 382272 1024 :=
  (((interval382272.append interval382400).append (interval382528.append interval382656)).append ((interval382784.append interval382912).append (interval383040.append interval383168)))

end Sic4.Anchor.Replay.GraphTrace
