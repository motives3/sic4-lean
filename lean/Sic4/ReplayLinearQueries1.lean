import Sic4.ReplayLinearSpan
import Sic4.ReplayLinearTarget

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span finalTest 2950 3000 := by decide +kernel
private theorem cert1 : Span finalTest 3000 3042 := by decide +kernel
private theorem cert2 : Span finalTest 3042 3104 := by decide +kernel
private theorem cert3 : Span finalTest 3104 3159 := by decide +kernel
private theorem cert4 : Span finalTest 3159 3208 := by decide +kernel
private theorem cert5 : Span finalTest 3208 3249 := by decide +kernel
private theorem cert6 : Span finalTest 3249 3284 := by decide +kernel
private theorem cert7 : Span finalTest 3284 3326 := by decide +kernel
private theorem cert8 : Span finalTest 3326 3362 := by decide +kernel
private theorem cert9 : Span finalTest 3362 3401 := by decide +kernel
private theorem cert10 : Span finalTest 3401 3443 := by decide +kernel
private theorem cert11 : Span finalTest 3443 3485 := by decide +kernel
private theorem cert12 : Span finalTest 3485 3525 := by decide +kernel
private theorem cert13 : Span finalTest 3525 3565 := by decide +kernel
private theorem cert14 : Span finalTest 3565 3598 := by decide +kernel
private theorem cert15 : Span finalTest 3598 3631 := by decide +kernel
private theorem cert16 : Span finalTest 3631 3670 := by decide +kernel
private theorem cert17 : Span finalTest 3670 3714 := by decide +kernel
private theorem cert18 : Span finalTest 3714 3750 := by decide +kernel
private theorem cert19 : Span finalTest 3750 3786 := by decide +kernel
private theorem cert20 : Span finalTest 3786 3816 := by decide +kernel
private theorem cert21 : Span finalTest 3816 3851 := by decide +kernel
private theorem cert22 : Span finalTest 3851 3885 := by decide +kernel
private theorem cert23 : Span finalTest 3885 3921 := by decide +kernel
private theorem cert24 : Span finalTest 3921 3957 := by decide +kernel
private theorem cert25 : Span finalTest 3957 3998 := by decide +kernel
private theorem cert26 : Span finalTest 3998 4030 := by decide +kernel
private theorem cert27 : Span finalTest 4030 4066 := by decide +kernel
private theorem cert28 : Span finalTest 4066 4105 := by decide +kernel
private theorem cert29 : Span finalTest 4105 4148 := by decide +kernel
private theorem cert30 : Span finalTest 4148 4187 := by decide +kernel
private theorem cert31 : Span finalTest 4187 4226 := by decide +kernel
private theorem cert32 : Span finalTest 4226 4273 := by decide +kernel
private theorem cert33 : Span finalTest 4273 4308 := by decide +kernel
private theorem cert34 : Span finalTest 4308 4342 := by decide +kernel
private theorem cert35 : Span finalTest 4342 4380 := by decide +kernel
private theorem cert36 : Span finalTest 4380 4424 := by decide +kernel
private theorem cert37 : Span finalTest 4424 4469 := by decide +kernel
private theorem cert38 : Span finalTest 4469 4507 := by decide +kernel
private theorem cert39 : Span finalTest 4507 4533 := by decide +kernel
private theorem cert40 : Span finalTest 4533 4555 := by decide +kernel
private theorem cert41 : Span finalTest 4555 4580 := by decide +kernel
private theorem cert42 : Span finalTest 4580 4605 := by decide +kernel
private theorem cert43 : Span finalTest 4605 4634 := by decide +kernel
private theorem cert44 : Span finalTest 4634 4669 := by decide +kernel
private theorem cert45 : Span finalTest 4669 4701 := by decide +kernel
private theorem cert46 : Span finalTest 4701 4736 := by decide +kernel
private theorem cert47 : Span finalTest 4736 4774 := by decide +kernel
private theorem cert48 : Span finalTest 4774 4807 := by decide +kernel
private theorem cert49 : Span finalTest 4807 4848 := by decide +kernel
private theorem cert50 : Span finalTest 4848 4880 := by decide +kernel
private theorem cert51 : Span finalTest 4880 4905 := by decide +kernel
private theorem cert52 : Span finalTest 4905 4929 := by decide +kernel
private theorem cert53 : Span finalTest 4929 4964 := by decide +kernel
private theorem cert54 : Span finalTest 4964 4998 := by decide +kernel
private theorem cert55 : Span finalTest 4998 5018 := by decide +kernel
private theorem cert56 : Span finalTest 5018 5034 := by decide +kernel
private theorem cert57 : Span finalTest 5034 5062 := by decide +kernel
private theorem cert58 : Span finalTest 5062 5107 := by decide +kernel
private theorem cert59 : Span finalTest 5107 5142 := by decide +kernel
private theorem cert60 : Span finalTest 5142 5174 := by decide +kernel
private theorem cert61 : Span finalTest 5174 5201 := by decide +kernel
private theorem cert62 : Span finalTest 5201 5226 := by decide +kernel
private theorem cert63 : Span finalTest 5226 5245 := by decide +kernel
private theorem cert64 : Span finalTest 5245 5268 := by decide +kernel
private theorem cert65 : Span finalTest 5268 5298 := by decide +kernel
private theorem cert66 : Span finalTest 5298 5337 := by decide +kernel
private theorem cert67 : Span finalTest 5337 5372 := by decide +kernel
private theorem cert68 : Span finalTest 5372 5413 := by decide +kernel
private theorem cert69 : Span finalTest 5413 5447 := by decide +kernel
private theorem cert70 : Span finalTest 5447 5472 := by decide +kernel
private theorem cert71 : Span finalTest 5472 5498 := by decide +kernel
private theorem cert72 : Span finalTest 5498 5542 := by decide +kernel
private theorem cert73 : Span finalTest 5542 5580 := by decide +kernel
private theorem cert74 : Span finalTest 5580 5621 := by decide +kernel
private theorem cert75 : Span finalTest 5621 5658 := by decide +kernel
private theorem cert76 : Span finalTest 5658 5686 := by decide +kernel
private theorem cert77 : Span finalTest 5686 5713 := by decide +kernel
private theorem cert78 : Span finalTest 5713 5748 := by decide +kernel
private theorem cert79 : Span finalTest 5748 5785 := by decide +kernel
private theorem cert80 : Span finalTest 5785 5819 := by decide +kernel
private theorem cert81 : Span finalTest 5819 5855 := by decide +kernel
private theorem cert82 : Span finalTest 5855 5887 := by decide +kernel
private theorem cert83 : Span finalTest 5887 5900 := by decide +kernel

theorem Queries1 : Holds finalTest 2950 5900 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Holds.concat (Span.holds cert3) (Span.holds cert4)))) (Holds.concat (Holds.concat (Span.holds cert5) (Span.holds cert6)) (Holds.concat (Span.holds cert7) (Holds.concat (Span.holds cert8) (Span.holds cert9))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert10) (Span.holds cert11)) (Holds.concat (Span.holds cert12) (Holds.concat (Span.holds cert13) (Span.holds cert14)))) (Holds.concat (Holds.concat (Span.holds cert15) (Holds.concat (Span.holds cert16) (Span.holds cert17))) (Holds.concat (Span.holds cert18) (Holds.concat (Span.holds cert19) (Span.holds cert20)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert21) (Span.holds cert22)) (Holds.concat (Span.holds cert23) (Holds.concat (Span.holds cert24) (Span.holds cert25)))) (Holds.concat (Holds.concat (Span.holds cert26) (Span.holds cert27)) (Holds.concat (Span.holds cert28) (Holds.concat (Span.holds cert29) (Span.holds cert30))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert31) (Span.holds cert32)) (Holds.concat (Span.holds cert33) (Holds.concat (Span.holds cert34) (Span.holds cert35)))) (Holds.concat (Holds.concat (Span.holds cert36) (Holds.concat (Span.holds cert37) (Span.holds cert38))) (Holds.concat (Span.holds cert39) (Holds.concat (Span.holds cert40) (Span.holds cert41))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert42) (Span.holds cert43)) (Holds.concat (Span.holds cert44) (Holds.concat (Span.holds cert45) (Span.holds cert46)))) (Holds.concat (Holds.concat (Span.holds cert47) (Span.holds cert48)) (Holds.concat (Span.holds cert49) (Holds.concat (Span.holds cert50) (Span.holds cert51))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert52) (Span.holds cert53)) (Holds.concat (Span.holds cert54) (Holds.concat (Span.holds cert55) (Span.holds cert56)))) (Holds.concat (Holds.concat (Span.holds cert57) (Holds.concat (Span.holds cert58) (Span.holds cert59))) (Holds.concat (Span.holds cert60) (Holds.concat (Span.holds cert61) (Span.holds cert62)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert63) (Span.holds cert64)) (Holds.concat (Span.holds cert65) (Holds.concat (Span.holds cert66) (Span.holds cert67)))) (Holds.concat (Holds.concat (Span.holds cert68) (Span.holds cert69)) (Holds.concat (Span.holds cert70) (Holds.concat (Span.holds cert71) (Span.holds cert72))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert73) (Span.holds cert74)) (Holds.concat (Span.holds cert75) (Holds.concat (Span.holds cert76) (Span.holds cert77)))) (Holds.concat (Holds.concat (Span.holds cert78) (Holds.concat (Span.holds cert79) (Span.holds cert80))) (Holds.concat (Span.holds cert81) (Holds.concat (Span.holds cert82) (Span.holds cert83))))))))

end Sic4.Anchor.Replay.Linear
