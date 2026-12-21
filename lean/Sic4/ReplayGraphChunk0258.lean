import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 266561 through 267584. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval266560 : Range fixed 266560 128 := verified_hot (by decide +kernel)
private theorem interval266688 : Range fixed 266688 128 := verified_hot (by decide +kernel)
private theorem interval266816 : Range fixed 266816 128 := verified_hot (by decide +kernel)
private theorem interval266944 : Range fixed 266944 128 := verified_hot (by decide +kernel)
private theorem interval267072 : Range fixed 267072 128 := verified_hot (by decide +kernel)
private theorem interval267200 : Range fixed 267200 128 := verified_hot (by decide +kernel)
private theorem interval267328 : Range fixed 267328 128 := verified_hot (by decide +kernel)
private theorem interval267456 : Range fixed 267456 128 := verified_hot (by decide +kernel)

theorem page258 : Range fixed 266560 1024 :=
  (((interval266560.append interval266688).append (interval266816.append interval266944)).append ((interval267072.append interval267200).append (interval267328.append interval267456)))

end Sic4.Anchor.Replay.GraphTrace
