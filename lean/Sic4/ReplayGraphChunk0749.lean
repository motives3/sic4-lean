import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 769345 through 770368. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval769344 : Range fixed 769344 128 := verified_hot (by decide +kernel)
private theorem interval769472 : Range fixed 769472 128 := verified_hot (by decide +kernel)
private theorem interval769600 : Range fixed 769600 128 := verified_hot (by decide +kernel)
private theorem interval769728 : Range fixed 769728 128 := verified_hot (by decide +kernel)
private theorem interval769856 : Range fixed 769856 128 := verified_hot (by decide +kernel)
private theorem interval769984 : Range fixed 769984 128 := verified_hot (by decide +kernel)
private theorem interval770112 : Range fixed 770112 128 := verified_hot (by decide +kernel)
private theorem interval770240 : Range fixed 770240 128 := verified_hot (by decide +kernel)

theorem page749 : Range fixed 769344 1024 :=
  (((interval769344.append interval769472).append (interval769600.append interval769728)).append ((interval769856.append interval769984).append (interval770112.append interval770240)))

end Sic4.Anchor.Replay.GraphTrace
