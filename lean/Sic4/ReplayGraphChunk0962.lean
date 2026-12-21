import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 987457 through 988480. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval987456 : Range fixed 987456 128 := verified_hot (by decide +kernel)
private theorem interval987584 : Range fixed 987584 128 := verified_hot (by decide +kernel)
private theorem interval987712 : Range fixed 987712 128 := verified_hot (by decide +kernel)
private theorem interval987840 : Range fixed 987840 128 := verified_hot (by decide +kernel)
private theorem interval987968 : Range fixed 987968 128 := verified_hot (by decide +kernel)
private theorem interval988096 : Range fixed 988096 128 := verified_hot (by decide +kernel)
private theorem interval988224 : Range fixed 988224 128 := verified_hot (by decide +kernel)
private theorem interval988352 : Range fixed 988352 128 := verified_hot (by decide +kernel)

theorem page962 : Range fixed 987456 1024 :=
  (((interval987456.append interval987584).append (interval987712.append interval987840)).append ((interval987968.append interval988096).append (interval988224.append interval988352)))

end Sic4.Anchor.Replay.GraphTrace
