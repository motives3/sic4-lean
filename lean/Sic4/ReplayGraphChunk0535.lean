import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 550209 through 551232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval550208 : Range fixed 550208 128 := verified_hot (by decide +kernel)
private theorem interval550336 : Range fixed 550336 128 := verified_hot (by decide +kernel)
private theorem interval550464 : Range fixed 550464 128 := verified_hot (by decide +kernel)
private theorem interval550592 : Range fixed 550592 128 := verified_hot (by decide +kernel)
private theorem interval550720 : Range fixed 550720 128 := verified_hot (by decide +kernel)
private theorem interval550848 : Range fixed 550848 128 := verified_hot (by decide +kernel)
private theorem interval550976 : Range fixed 550976 128 := verified_hot (by decide +kernel)
private theorem interval551104 : Range fixed 551104 128 := verified_hot (by decide +kernel)

theorem page535 : Range fixed 550208 1024 :=
  (((interval550208.append interval550336).append (interval550464.append interval550592)).append ((interval550720.append interval550848).append (interval550976.append interval551104)))

end Sic4.Anchor.Replay.GraphTrace
