import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 346433 through 347456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval346432 : Range fixed 346432 128 := verified_hot (by decide +kernel)
private theorem interval346560 : Range fixed 346560 128 := verified_hot (by decide +kernel)
private theorem interval346688 : Range fixed 346688 128 := verified_hot (by decide +kernel)
private theorem interval346816 : Range fixed 346816 128 := verified_hot (by decide +kernel)
private theorem interval346944 : Range fixed 346944 128 := verified_hot (by decide +kernel)
private theorem interval347072 : Range fixed 347072 128 := verified_hot (by decide +kernel)
private theorem interval347200 : Range fixed 347200 128 := verified_hot (by decide +kernel)
private theorem interval347328 : Range fixed 347328 128 := verified_hot (by decide +kernel)

theorem page336 : Range fixed 346432 1024 :=
  (((interval346432.append interval346560).append (interval346688.append interval346816)).append ((interval346944.append interval347072).append (interval347200.append interval347328)))

end Sic4.Anchor.Replay.GraphTrace
