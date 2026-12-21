import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 520513 through 521536. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval520512 : Range fixed 520512 128 := verified_hot (by decide +kernel)
private theorem interval520640 : Range fixed 520640 128 := verified_hot (by decide +kernel)
private theorem interval520768 : Range fixed 520768 128 := verified_hot (by decide +kernel)
private theorem interval520896 : Range fixed 520896 128 := verified_hot (by decide +kernel)
private theorem interval521024 : Range fixed 521024 128 := verified_hot (by decide +kernel)
private theorem interval521152 : Range fixed 521152 128 := verified_hot (by decide +kernel)
private theorem interval521280 : Range fixed 521280 128 := verified_hot (by decide +kernel)
private theorem interval521408 : Range fixed 521408 128 := verified_hot (by decide +kernel)

theorem page506 : Range fixed 520512 1024 :=
  (((interval520512.append interval520640).append (interval520768.append interval520896)).append ((interval521024.append interval521152).append (interval521280.append interval521408)))

end Sic4.Anchor.Replay.GraphTrace
