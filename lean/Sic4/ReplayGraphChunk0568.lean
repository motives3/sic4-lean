import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 584001 through 585024. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval584000 : Range fixed 584000 128 := verified_hot (by decide +kernel)
private theorem interval584128 : Range fixed 584128 128 := verified_hot (by decide +kernel)
private theorem interval584256 : Range fixed 584256 128 := verified_hot (by decide +kernel)
private theorem interval584384 : Range fixed 584384 128 := verified_hot (by decide +kernel)
private theorem interval584512 : Range fixed 584512 128 := verified_hot (by decide +kernel)
private theorem interval584640 : Range fixed 584640 128 := verified_hot (by decide +kernel)
private theorem interval584768 : Range fixed 584768 128 := verified_hot (by decide +kernel)
private theorem interval584896 : Range fixed 584896 128 := verified_hot (by decide +kernel)

theorem page568 : Range fixed 584000 1024 :=
  (((interval584000.append interval584128).append (interval584256.append interval584384)).append ((interval584512.append interval584640).append (interval584768.append interval584896)))

end Sic4.Anchor.Replay.GraphTrace
