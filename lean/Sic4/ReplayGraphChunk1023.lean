import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1049921 through 1050944. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1049920 : Range fixed 1049920 128 := verified_hot (by decide +kernel)
private theorem interval1050048 : Range fixed 1050048 128 := verified_hot (by decide +kernel)
private theorem interval1050176 : Range fixed 1050176 128 := verified_hot (by decide +kernel)
private theorem interval1050304 : Range fixed 1050304 128 := verified_hot (by decide +kernel)
private theorem interval1050432 : Range fixed 1050432 128 := verified_hot (by decide +kernel)
private theorem interval1050560 : Range fixed 1050560 128 := verified_hot (by decide +kernel)
private theorem interval1050688 : Range fixed 1050688 128 := verified_hot (by decide +kernel)
private theorem interval1050816 : Range fixed 1050816 128 := verified_hot (by decide +kernel)

theorem page1023 : Range fixed 1049920 1024 :=
  (((interval1049920.append interval1050048).append (interval1050176.append interval1050304)).append ((interval1050432.append interval1050560).append (interval1050688.append interval1050816)))

end Sic4.Anchor.Replay.GraphTrace
