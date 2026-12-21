import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 288065 through 289088. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval288064 : Range fixed 288064 128 := verified_hot (by decide +kernel)
private theorem interval288192 : Range fixed 288192 128 := verified_hot (by decide +kernel)
private theorem interval288320 : Range fixed 288320 128 := verified_hot (by decide +kernel)
private theorem interval288448 : Range fixed 288448 128 := verified_hot (by decide +kernel)
private theorem interval288576 : Range fixed 288576 128 := verified_hot (by decide +kernel)
private theorem interval288704 : Range fixed 288704 128 := verified_hot (by decide +kernel)
private theorem interval288832 : Range fixed 288832 128 := verified_hot (by decide +kernel)
private theorem interval288960 : Range fixed 288960 128 := verified_hot (by decide +kernel)

theorem page279 : Range fixed 288064 1024 :=
  (((interval288064.append interval288192).append (interval288320.append interval288448)).append ((interval288576.append interval288704).append (interval288832.append interval288960)))

end Sic4.Anchor.Replay.GraphTrace
