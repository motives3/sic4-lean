import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 551233 through 552256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval551232 : Range fixed 551232 128 := verified_hot (by decide +kernel)
private theorem interval551360 : Range fixed 551360 128 := verified_hot (by decide +kernel)
private theorem interval551488 : Range fixed 551488 128 := verified_hot (by decide +kernel)
private theorem interval551616 : Range fixed 551616 128 := verified_hot (by decide +kernel)
private theorem interval551744 : Range fixed 551744 128 := verified_hot (by decide +kernel)
private theorem interval551872 : Range fixed 551872 128 := verified_hot (by decide +kernel)
private theorem interval552000 : Range fixed 552000 128 := verified_hot (by decide +kernel)
private theorem interval552128 : Range fixed 552128 128 := verified_hot (by decide +kernel)

theorem page536 : Range fixed 551232 1024 :=
  (((interval551232.append interval551360).append (interval551488.append interval551616)).append ((interval551744.append interval551872).append (interval552000.append interval552128)))

end Sic4.Anchor.Replay.GraphTrace
