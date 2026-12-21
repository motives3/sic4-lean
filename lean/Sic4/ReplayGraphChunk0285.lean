import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 294209 through 295232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval294208 : Range fixed 294208 128 := verified_hot (by decide +kernel)
private theorem interval294336 : Range fixed 294336 128 := verified_hot (by decide +kernel)
private theorem interval294464 : Range fixed 294464 128 := verified_hot (by decide +kernel)
private theorem interval294592 : Range fixed 294592 128 := verified_hot (by decide +kernel)
private theorem interval294720 : Range fixed 294720 128 := verified_hot (by decide +kernel)
private theorem interval294848 : Range fixed 294848 128 := verified_hot (by decide +kernel)
private theorem interval294976 : Range fixed 294976 128 := verified_hot (by decide +kernel)
private theorem interval295104 : Range fixed 295104 128 := verified_hot (by decide +kernel)

theorem page285 : Range fixed 294208 1024 :=
  (((interval294208.append interval294336).append (interval294464.append interval294592)).append ((interval294720.append interval294848).append (interval294976.append interval295104)))

end Sic4.Anchor.Replay.GraphTrace
