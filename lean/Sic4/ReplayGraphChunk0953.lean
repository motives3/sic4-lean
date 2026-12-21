import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 978241 through 979264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval978240 : Range fixed 978240 128 := verified_hot (by decide +kernel)
private theorem interval978368 : Range fixed 978368 128 := verified_hot (by decide +kernel)
private theorem interval978496 : Range fixed 978496 128 := verified_hot (by decide +kernel)
private theorem interval978624 : Range fixed 978624 128 := verified_hot (by decide +kernel)
private theorem interval978752 : Range fixed 978752 128 := verified_hot (by decide +kernel)
private theorem interval978880 : Range fixed 978880 128 := verified_hot (by decide +kernel)
private theorem interval979008 : Range fixed 979008 128 := verified_hot (by decide +kernel)
private theorem interval979136 : Range fixed 979136 128 := verified_hot (by decide +kernel)

theorem page953 : Range fixed 978240 1024 :=
  (((interval978240.append interval978368).append (interval978496.append interval978624)).append ((interval978752.append interval978880).append (interval979008.append interval979136)))

end Sic4.Anchor.Replay.GraphTrace
