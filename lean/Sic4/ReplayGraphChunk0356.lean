import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 366913 through 367936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval366912 : Range fixed 366912 128 := verified_hot (by decide +kernel)
private theorem interval367040 : Range fixed 367040 128 := verified_hot (by decide +kernel)
private theorem interval367168 : Range fixed 367168 128 := verified_hot (by decide +kernel)
private theorem interval367296 : Range fixed 367296 128 := verified_hot (by decide +kernel)
private theorem interval367424 : Range fixed 367424 128 := verified_hot (by decide +kernel)
private theorem interval367552 : Range fixed 367552 128 := verified_hot (by decide +kernel)
private theorem interval367680 : Range fixed 367680 128 := verified_hot (by decide +kernel)
private theorem interval367808 : Range fixed 367808 128 := verified_hot (by decide +kernel)

theorem page356 : Range fixed 366912 1024 :=
  (((interval366912.append interval367040).append (interval367168.append interval367296)).append ((interval367424.append interval367552).append (interval367680.append interval367808)))

end Sic4.Anchor.Replay.GraphTrace
