import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 916801 through 917824. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval916800 : Range fixed 916800 128 := verified_hot (by decide +kernel)
private theorem interval916928 : Range fixed 916928 128 := verified_hot (by decide +kernel)
private theorem interval917056 : Range fixed 917056 128 := verified_hot (by decide +kernel)
private theorem interval917184 : Range fixed 917184 128 := verified_hot (by decide +kernel)
private theorem interval917312 : Range fixed 917312 128 := verified_hot (by decide +kernel)
private theorem interval917440 : Range fixed 917440 128 := verified_hot (by decide +kernel)
private theorem interval917568 : Range fixed 917568 128 := verified_hot (by decide +kernel)
private theorem interval917696 : Range fixed 917696 128 := verified_hot (by decide +kernel)

theorem page893 : Range fixed 916800 1024 :=
  (((interval916800.append interval916928).append (interval917056.append interval917184)).append ((interval917312.append interval917440).append (interval917568.append interval917696)))

end Sic4.Anchor.Replay.GraphTrace
