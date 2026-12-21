import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 743745 through 744768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval743744 : Range fixed 743744 128 := verified_hot (by decide +kernel)
private theorem interval743872 : Range fixed 743872 128 := verified_hot (by decide +kernel)
private theorem interval744000 : Range fixed 744000 128 := verified_hot (by decide +kernel)
private theorem interval744128 : Range fixed 744128 128 := verified_hot (by decide +kernel)
private theorem interval744256 : Range fixed 744256 128 := verified_hot (by decide +kernel)
private theorem interval744384 : Range fixed 744384 128 := verified_hot (by decide +kernel)
private theorem interval744512 : Range fixed 744512 128 := verified_hot (by decide +kernel)
private theorem interval744640 : Range fixed 744640 128 := verified_hot (by decide +kernel)

theorem page724 : Range fixed 743744 1024 :=
  (((interval743744.append interval743872).append (interval744000.append interval744128)).append ((interval744256.append interval744384).append (interval744512.append interval744640)))

end Sic4.Anchor.Replay.GraphTrace
