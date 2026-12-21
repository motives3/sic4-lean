import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 815425 through 816448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval815424 : Range fixed 815424 128 := verified_hot (by decide +kernel)
private theorem interval815552 : Range fixed 815552 128 := verified_hot (by decide +kernel)
private theorem interval815680 : Range fixed 815680 128 := verified_hot (by decide +kernel)
private theorem interval815808 : Range fixed 815808 128 := verified_hot (by decide +kernel)
private theorem interval815936 : Range fixed 815936 128 := verified_hot (by decide +kernel)
private theorem interval816064 : Range fixed 816064 128 := verified_hot (by decide +kernel)
private theorem interval816192 : Range fixed 816192 128 := verified_hot (by decide +kernel)
private theorem interval816320 : Range fixed 816320 128 := verified_hot (by decide +kernel)

theorem page794 : Range fixed 815424 1024 :=
  (((interval815424.append interval815552).append (interval815680.append interval815808)).append ((interval815936.append interval816064).append (interval816192.append interval816320)))

end Sic4.Anchor.Replay.GraphTrace
