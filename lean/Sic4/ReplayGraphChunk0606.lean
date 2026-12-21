import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 622913 through 623936. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval622912 : Range fixed 622912 128 := verified_hot (by decide +kernel)
private theorem interval623040 : Range fixed 623040 128 := verified_hot (by decide +kernel)
private theorem interval623168 : Range fixed 623168 128 := verified_hot (by decide +kernel)
private theorem interval623296 : Range fixed 623296 128 := verified_hot (by decide +kernel)
private theorem interval623424 : Range fixed 623424 128 := verified_hot (by decide +kernel)
private theorem interval623552 : Range fixed 623552 128 := verified_hot (by decide +kernel)
private theorem interval623680 : Range fixed 623680 128 := verified_hot (by decide +kernel)
private theorem interval623808 : Range fixed 623808 128 := verified_hot (by decide +kernel)

theorem page606 : Range fixed 622912 1024 :=
  (((interval622912.append interval623040).append (interval623168.append interval623296)).append ((interval623424.append interval623552).append (interval623680.append interval623808)))

end Sic4.Anchor.Replay.GraphTrace
