import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 23873 through 24896. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval23872 : Range fixed 23872 128 := verified_hot (by decide +kernel)
private theorem interval24000 : Range fixed 24000 128 := verified_hot (by decide +kernel)
private theorem interval24128 : Range fixed 24128 128 := verified_hot (by decide +kernel)
private theorem interval24256 : Range fixed 24256 128 := verified_hot (by decide +kernel)
private theorem interval24384 : Range fixed 24384 128 := verified_hot (by decide +kernel)
private theorem interval24512 : Range fixed 24512 128 := verified_hot (by decide +kernel)
private theorem interval24640 : Range fixed 24640 128 := verified_hot (by decide +kernel)
private theorem interval24768 : Range fixed 24768 128 := verified_hot (by decide +kernel)

theorem page21 : Range fixed 23872 1024 :=
  (((interval23872.append interval24000).append (interval24128.append interval24256)).append ((interval24384.append interval24512).append (interval24640.append interval24768)))

end Sic4.Anchor.Replay.GraphTrace
