import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 760129 through 761152. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval760128 : Range fixed 760128 128 := verified_hot (by decide +kernel)
private theorem interval760256 : Range fixed 760256 128 := verified_hot (by decide +kernel)
private theorem interval760384 : Range fixed 760384 128 := verified_hot (by decide +kernel)
private theorem interval760512 : Range fixed 760512 128 := verified_hot (by decide +kernel)
private theorem interval760640 : Range fixed 760640 128 := verified_hot (by decide +kernel)
private theorem interval760768 : Range fixed 760768 128 := verified_hot (by decide +kernel)
private theorem interval760896 : Range fixed 760896 128 := verified_hot (by decide +kernel)
private theorem interval761024 : Range fixed 761024 128 := verified_hot (by decide +kernel)

theorem page740 : Range fixed 760128 1024 :=
  (((interval760128.append interval760256).append (interval760384.append interval760512)).append ((interval760640.append interval760768).append (interval760896.append interval761024)))

end Sic4.Anchor.Replay.GraphTrace
