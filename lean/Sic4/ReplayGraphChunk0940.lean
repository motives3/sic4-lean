import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 964929 through 965952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval964928 : Range fixed 964928 128 := verified_hot (by decide +kernel)
private theorem interval965056 : Range fixed 965056 128 := verified_hot (by decide +kernel)
private theorem interval965184 : Range fixed 965184 128 := verified_hot (by decide +kernel)
private theorem interval965312 : Range fixed 965312 128 := verified_hot (by decide +kernel)
private theorem interval965440 : Range fixed 965440 128 := verified_hot (by decide +kernel)
private theorem interval965568 : Range fixed 965568 128 := verified_hot (by decide +kernel)
private theorem interval965696 : Range fixed 965696 128 := verified_hot (by decide +kernel)
private theorem interval965824 : Range fixed 965824 128 := verified_hot (by decide +kernel)

theorem page940 : Range fixed 964928 1024 :=
  (((interval964928.append interval965056).append (interval965184.append interval965312)).append ((interval965440.append interval965568).append (interval965696.append interval965824)))

end Sic4.Anchor.Replay.GraphTrace
