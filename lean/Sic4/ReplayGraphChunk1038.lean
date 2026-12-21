import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1065281 through 1066304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1065280 : Range fixed 1065280 128 := verified_hot (by decide +kernel)
private theorem interval1065408 : Range fixed 1065408 128 := verified_hot (by decide +kernel)
private theorem interval1065536 : Range fixed 1065536 128 := verified_hot (by decide +kernel)
private theorem interval1065664 : Range fixed 1065664 128 := verified_hot (by decide +kernel)
private theorem interval1065792 : Range fixed 1065792 128 := verified_hot (by decide +kernel)
private theorem interval1065920 : Range fixed 1065920 128 := verified_hot (by decide +kernel)
private theorem interval1066048 : Range fixed 1066048 128 := verified_hot (by decide +kernel)
private theorem interval1066176 : Range fixed 1066176 128 := verified_hot (by decide +kernel)

theorem page1038 : Range fixed 1065280 1024 :=
  (((interval1065280.append interval1065408).append (interval1065536.append interval1065664)).append ((interval1065792.append interval1065920).append (interval1066048.append interval1066176)))

end Sic4.Anchor.Replay.GraphTrace
