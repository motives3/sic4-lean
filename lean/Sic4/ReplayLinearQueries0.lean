import Sic4.ReplayLinearSpan
import Sic4.ReplayLinearTarget

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span finalTest 0 96 := by decide +kernel
private theorem cert1 : Span finalTest 96 183 := by decide +kernel
private theorem cert2 : Span finalTest 183 240 := by decide +kernel
private theorem cert3 : Span finalTest 240 297 := by decide +kernel
private theorem cert4 : Span finalTest 297 350 := by decide +kernel
private theorem cert5 : Span finalTest 350 394 := by decide +kernel
private theorem cert6 : Span finalTest 394 449 := by decide +kernel
private theorem cert7 : Span finalTest 449 503 := by decide +kernel
private theorem cert8 : Span finalTest 503 561 := by decide +kernel
private theorem cert9 : Span finalTest 561 608 := by decide +kernel
private theorem cert10 : Span finalTest 608 663 := by decide +kernel
private theorem cert11 : Span finalTest 663 709 := by decide +kernel
private theorem cert12 : Span finalTest 709 737 := by decide +kernel
private theorem cert13 : Span finalTest 737 784 := by decide +kernel
private theorem cert14 : Span finalTest 784 823 := by decide +kernel
private theorem cert15 : Span finalTest 823 872 := by decide +kernel
private theorem cert16 : Span finalTest 872 913 := by decide +kernel
private theorem cert17 : Span finalTest 913 953 := by decide +kernel
private theorem cert18 : Span finalTest 953 986 := by decide +kernel
private theorem cert19 : Span finalTest 986 1033 := by decide +kernel
private theorem cert20 : Span finalTest 1033 1087 := by decide +kernel
private theorem cert21 : Span finalTest 1087 1123 := by decide +kernel
private theorem cert22 : Span finalTest 1123 1174 := by decide +kernel
private theorem cert23 : Span finalTest 1174 1216 := by decide +kernel
private theorem cert24 : Span finalTest 1216 1249 := by decide +kernel
private theorem cert25 : Span finalTest 1249 1291 := by decide +kernel
private theorem cert26 : Span finalTest 1291 1351 := by decide +kernel
private theorem cert27 : Span finalTest 1351 1394 := by decide +kernel
private theorem cert28 : Span finalTest 1394 1440 := by decide +kernel
private theorem cert29 : Span finalTest 1440 1480 := by decide +kernel
private theorem cert30 : Span finalTest 1480 1529 := by decide +kernel
private theorem cert31 : Span finalTest 1529 1569 := by decide +kernel
private theorem cert32 : Span finalTest 1569 1611 := by decide +kernel
private theorem cert33 : Span finalTest 1611 1655 := by decide +kernel
private theorem cert34 : Span finalTest 1655 1704 := by decide +kernel
private theorem cert35 : Span finalTest 1704 1749 := by decide +kernel
private theorem cert36 : Span finalTest 1749 1799 := by decide +kernel
private theorem cert37 : Span finalTest 1799 1851 := by decide +kernel
private theorem cert38 : Span finalTest 1851 1899 := by decide +kernel
private theorem cert39 : Span finalTest 1899 1937 := by decide +kernel
private theorem cert40 : Span finalTest 1937 1973 := by decide +kernel
private theorem cert41 : Span finalTest 1973 2013 := by decide +kernel
private theorem cert42 : Span finalTest 2013 2055 := by decide +kernel
private theorem cert43 : Span finalTest 2055 2084 := by decide +kernel
private theorem cert44 : Span finalTest 2084 2114 := by decide +kernel
private theorem cert45 : Span finalTest 2114 2151 := by decide +kernel
private theorem cert46 : Span finalTest 2151 2183 := by decide +kernel
private theorem cert47 : Span finalTest 2183 2218 := by decide +kernel
private theorem cert48 : Span finalTest 2218 2250 := by decide +kernel
private theorem cert49 : Span finalTest 2250 2288 := by decide +kernel
private theorem cert50 : Span finalTest 2288 2335 := by decide +kernel
private theorem cert51 : Span finalTest 2335 2409 := by decide +kernel
private theorem cert52 : Span finalTest 2409 2483 := by decide +kernel
private theorem cert53 : Span finalTest 2483 2563 := by decide +kernel
private theorem cert54 : Span finalTest 2563 2619 := by decide +kernel
private theorem cert55 : Span finalTest 2619 2673 := by decide +kernel
private theorem cert56 : Span finalTest 2673 2721 := by decide +kernel
private theorem cert57 : Span finalTest 2721 2765 := by decide +kernel
private theorem cert58 : Span finalTest 2765 2804 := by decide +kernel
private theorem cert59 : Span finalTest 2804 2840 := by decide +kernel
private theorem cert60 : Span finalTest 2840 2886 := by decide +kernel
private theorem cert61 : Span finalTest 2886 2948 := by decide +kernel
private theorem cert62 : Span finalTest 2948 2950 := by decide +kernel

theorem Queries0 : Holds finalTest 0 2950 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Holds.concat (Span.holds cert3) (Span.holds cert4)) (Holds.concat (Span.holds cert5) (Span.holds cert6)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert7) (Span.holds cert8)) (Holds.concat (Span.holds cert9) (Span.holds cert10))) (Holds.concat (Holds.concat (Span.holds cert11) (Span.holds cert12)) (Holds.concat (Span.holds cert13) (Span.holds cert14))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert15) (Span.holds cert16)) (Holds.concat (Span.holds cert17) (Span.holds cert18))) (Holds.concat (Holds.concat (Span.holds cert19) (Span.holds cert20)) (Holds.concat (Span.holds cert21) (Span.holds cert22)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert23) (Span.holds cert24)) (Holds.concat (Span.holds cert25) (Span.holds cert26))) (Holds.concat (Holds.concat (Span.holds cert27) (Span.holds cert28)) (Holds.concat (Span.holds cert29) (Span.holds cert30)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert31) (Span.holds cert32)) (Holds.concat (Span.holds cert33) (Span.holds cert34))) (Holds.concat (Holds.concat (Span.holds cert35) (Span.holds cert36)) (Holds.concat (Span.holds cert37) (Span.holds cert38)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert39) (Span.holds cert40)) (Holds.concat (Span.holds cert41) (Span.holds cert42))) (Holds.concat (Holds.concat (Span.holds cert43) (Span.holds cert44)) (Holds.concat (Span.holds cert45) (Span.holds cert46))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert47) (Span.holds cert48)) (Holds.concat (Span.holds cert49) (Span.holds cert50))) (Holds.concat (Holds.concat (Span.holds cert51) (Span.holds cert52)) (Holds.concat (Span.holds cert53) (Span.holds cert54)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert55) (Span.holds cert56)) (Holds.concat (Span.holds cert57) (Span.holds cert58))) (Holds.concat (Holds.concat (Span.holds cert59) (Span.holds cert60)) (Holds.concat (Span.holds cert61) (Span.holds cert62)))))))

end Sic4.Anchor.Replay.Linear
