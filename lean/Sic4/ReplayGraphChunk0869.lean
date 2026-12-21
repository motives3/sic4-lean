import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 892225 through 893248. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval892224 : Range fixed 892224 128 := verified_hot (by decide +kernel)
private theorem interval892352 : Range fixed 892352 128 := verified_hot (by decide +kernel)
private theorem interval892480 : Range fixed 892480 128 := verified_hot (by decide +kernel)
private theorem interval892608 : Range fixed 892608 128 := verified_hot (by decide +kernel)
private theorem interval892736 : Range fixed 892736 128 := verified_hot (by decide +kernel)
private theorem interval892864 : Range fixed 892864 128 := verified_hot (by decide +kernel)
private theorem interval892992 : Range fixed 892992 128 := verified_hot (by decide +kernel)
private theorem interval893120 : Range fixed 893120 128 := verified_hot (by decide +kernel)

theorem page869 : Range fixed 892224 1024 :=
  (((interval892224.append interval892352).append (interval892480.append interval892608)).append ((interval892736.append interval892864).append (interval892992.append interval893120)))

end Sic4.Anchor.Replay.GraphTrace
