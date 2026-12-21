import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 345409 through 346432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval345408 : Range fixed 345408 128 := verified_hot (by decide +kernel)
private theorem interval345536 : Range fixed 345536 128 := verified_hot (by decide +kernel)
private theorem interval345664 : Range fixed 345664 128 := verified_hot (by decide +kernel)
private theorem interval345792 : Range fixed 345792 128 := verified_hot (by decide +kernel)
private theorem interval345920 : Range fixed 345920 128 := verified_hot (by decide +kernel)
private theorem interval346048 : Range fixed 346048 128 := verified_hot (by decide +kernel)
private theorem interval346176 : Range fixed 346176 128 := verified_hot (by decide +kernel)
private theorem interval346304 : Range fixed 346304 128 := verified_hot (by decide +kernel)

theorem page335 : Range fixed 345408 1024 :=
  (((interval345408.append interval345536).append (interval345664.append interval345792)).append ((interval345920.append interval346048).append (interval346176.append interval346304)))

end Sic4.Anchor.Replay.GraphTrace
