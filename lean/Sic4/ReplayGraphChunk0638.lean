import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 655681 through 656704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval655680 : Range fixed 655680 128 := verified_hot (by decide +kernel)
private theorem interval655808 : Range fixed 655808 128 := verified_hot (by decide +kernel)
private theorem interval655936 : Range fixed 655936 128 := verified_hot (by decide +kernel)
private theorem interval656064 : Range fixed 656064 128 := verified_hot (by decide +kernel)
private theorem interval656192 : Range fixed 656192 128 := verified_hot (by decide +kernel)
private theorem interval656320 : Range fixed 656320 128 := verified_hot (by decide +kernel)
private theorem interval656448 : Range fixed 656448 128 := verified_hot (by decide +kernel)
private theorem interval656576 : Range fixed 656576 128 := verified_hot (by decide +kernel)

theorem page638 : Range fixed 655680 1024 :=
  (((interval655680.append interval655808).append (interval655936.append interval656064)).append ((interval656192.append interval656320).append (interval656448.append interval656576)))

end Sic4.Anchor.Replay.GraphTrace
