import Sic4.ReplayLinearSpan
import Sic4.ReplayLinearTarget

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span finalTest 5900 5926 := by decide +kernel
private theorem cert1 : Span finalTest 5926 5949 := by decide +kernel
private theorem cert2 : Span finalTest 5949 6001 := by decide +kernel
private theorem cert3 : Span finalTest 6001 6054 := by decide +kernel
private theorem cert4 : Span finalTest 6054 6087 := by decide +kernel
private theorem cert5 : Span finalTest 6087 6122 := by decide +kernel
private theorem cert6 : Span finalTest 6122 6178 := by decide +kernel
private theorem cert7 : Span finalTest 6178 6222 := by decide +kernel
private theorem cert8 : Span finalTest 6222 6275 := by decide +kernel
private theorem cert9 : Span finalTest 6275 6324 := by decide +kernel
private theorem cert10 : Span finalTest 6324 6367 := by decide +kernel
private theorem cert11 : Span finalTest 6367 6406 := by decide +kernel
private theorem cert12 : Span finalTest 6406 6448 := by decide +kernel
private theorem cert13 : Span finalTest 6448 6486 := by decide +kernel
private theorem cert14 : Span finalTest 6486 6512 := by decide +kernel
private theorem cert15 : Span finalTest 6512 6554 := by decide +kernel
private theorem cert16 : Span finalTest 6554 6587 := by decide +kernel
private theorem cert17 : Span finalTest 6587 6620 := by decide +kernel
private theorem cert18 : Span finalTest 6620 6663 := by decide +kernel
private theorem cert19 : Span finalTest 6663 6707 := by decide +kernel
private theorem cert20 : Span finalTest 6707 6753 := by decide +kernel
private theorem cert21 : Span finalTest 6753 6783 := by decide +kernel
private theorem cert22 : Span finalTest 6783 6813 := by decide +kernel
private theorem cert23 : Span finalTest 6813 6846 := by decide +kernel
private theorem cert24 : Span finalTest 6846 6885 := by decide +kernel
private theorem cert25 : Span finalTest 6885 6914 := by decide +kernel
private theorem cert26 : Span finalTest 6914 6936 := by decide +kernel
private theorem cert27 : Span finalTest 6936 6957 := by decide +kernel
private theorem cert28 : Span finalTest 6957 6984 := by decide +kernel
private theorem cert29 : Span finalTest 6984 7022 := by decide +kernel
private theorem cert30 : Span finalTest 7022 7057 := by decide +kernel
private theorem cert31 : Span finalTest 7057 7094 := by decide +kernel
private theorem cert32 : Span finalTest 7094 7123 := by decide +kernel
private theorem cert33 : Span finalTest 7123 7150 := by decide +kernel
private theorem cert34 : Span finalTest 7150 7190 := by decide +kernel
private theorem cert35 : Span finalTest 7190 7226 := by decide +kernel
private theorem cert36 : Span finalTest 7226 7261 := by decide +kernel
private theorem cert37 : Span finalTest 7261 7291 := by decide +kernel
private theorem cert38 : Span finalTest 7291 7322 := by decide +kernel
private theorem cert39 : Span finalTest 7322 7360 := by decide +kernel
private theorem cert40 : Span finalTest 7360 7397 := by decide +kernel
private theorem cert41 : Span finalTest 7397 7428 := by decide +kernel
private theorem cert42 : Span finalTest 7428 7459 := by decide +kernel
private theorem cert43 : Span finalTest 7459 7492 := by decide +kernel
private theorem cert44 : Span finalTest 7492 7534 := by decide +kernel
private theorem cert45 : Span finalTest 7534 7565 := by decide +kernel
private theorem cert46 : Span finalTest 7565 7614 := by decide +kernel
private theorem cert47 : Span finalTest 7614 7664 := by decide +kernel
private theorem cert48 : Span finalTest 7664 7702 := by decide +kernel
private theorem cert49 : Span finalTest 7702 7738 := by decide +kernel
private theorem cert50 : Span finalTest 7738 7774 := by decide +kernel
private theorem cert51 : Span finalTest 7774 7825 := by decide +kernel
private theorem cert52 : Span finalTest 7825 7872 := by decide +kernel
private theorem cert53 : Span finalTest 7872 7911 := by decide +kernel
private theorem cert54 : Span finalTest 7911 7938 := by decide +kernel
private theorem cert55 : Span finalTest 7938 7964 := by decide +kernel
private theorem cert56 : Span finalTest 7964 8002 := by decide +kernel
private theorem cert57 : Span finalTest 8002 8035 := by decide +kernel
private theorem cert58 : Span finalTest 8035 8074 := by decide +kernel
private theorem cert59 : Span finalTest 8074 8112 := by decide +kernel
private theorem cert60 : Span finalTest 8112 8149 := by decide +kernel
private theorem cert61 : Span finalTest 8149 8189 := by decide +kernel
private theorem cert62 : Span finalTest 8189 8230 := by decide +kernel
private theorem cert63 : Span finalTest 8230 8270 := by decide +kernel
private theorem cert64 : Span finalTest 8270 8295 := by decide +kernel
private theorem cert65 : Span finalTest 8295 8312 := by decide +kernel
private theorem cert66 : Span finalTest 8312 8353 := by decide +kernel
private theorem cert67 : Span finalTest 8353 8393 := by decide +kernel
private theorem cert68 : Span finalTest 8393 8434 := by decide +kernel
private theorem cert69 : Span finalTest 8434 8461 := by decide +kernel
private theorem cert70 : Span finalTest 8461 8498 := by decide +kernel
private theorem cert71 : Span finalTest 8498 8538 := by decide +kernel
private theorem cert72 : Span finalTest 8538 8577 := by decide +kernel
private theorem cert73 : Span finalTest 8577 8607 := by decide +kernel
private theorem cert74 : Span finalTest 8607 8632 := by decide +kernel
private theorem cert75 : Span finalTest 8632 8682 := by decide +kernel
private theorem cert76 : Span finalTest 8682 8726 := by decide +kernel
private theorem cert77 : Span finalTest 8726 8767 := by decide +kernel
private theorem cert78 : Span finalTest 8767 8815 := by decide +kernel
private theorem cert79 : Span finalTest 8815 8850 := by decide +kernel

theorem Queries2 : Holds finalTest 5900 8850 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Holds.concat (Span.holds cert3) (Span.holds cert4)))) (Holds.concat (Holds.concat (Span.holds cert5) (Span.holds cert6)) (Holds.concat (Span.holds cert7) (Holds.concat (Span.holds cert8) (Span.holds cert9))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert10) (Span.holds cert11)) (Holds.concat (Span.holds cert12) (Holds.concat (Span.holds cert13) (Span.holds cert14)))) (Holds.concat (Holds.concat (Span.holds cert15) (Span.holds cert16)) (Holds.concat (Span.holds cert17) (Holds.concat (Span.holds cert18) (Span.holds cert19)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert20) (Span.holds cert21)) (Holds.concat (Span.holds cert22) (Holds.concat (Span.holds cert23) (Span.holds cert24)))) (Holds.concat (Holds.concat (Span.holds cert25) (Span.holds cert26)) (Holds.concat (Span.holds cert27) (Holds.concat (Span.holds cert28) (Span.holds cert29))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert30) (Span.holds cert31)) (Holds.concat (Span.holds cert32) (Holds.concat (Span.holds cert33) (Span.holds cert34)))) (Holds.concat (Holds.concat (Span.holds cert35) (Span.holds cert36)) (Holds.concat (Span.holds cert37) (Holds.concat (Span.holds cert38) (Span.holds cert39))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert40) (Span.holds cert41)) (Holds.concat (Span.holds cert42) (Holds.concat (Span.holds cert43) (Span.holds cert44)))) (Holds.concat (Holds.concat (Span.holds cert45) (Span.holds cert46)) (Holds.concat (Span.holds cert47) (Holds.concat (Span.holds cert48) (Span.holds cert49))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert50) (Span.holds cert51)) (Holds.concat (Span.holds cert52) (Holds.concat (Span.holds cert53) (Span.holds cert54)))) (Holds.concat (Holds.concat (Span.holds cert55) (Span.holds cert56)) (Holds.concat (Span.holds cert57) (Holds.concat (Span.holds cert58) (Span.holds cert59)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert60) (Span.holds cert61)) (Holds.concat (Span.holds cert62) (Holds.concat (Span.holds cert63) (Span.holds cert64)))) (Holds.concat (Holds.concat (Span.holds cert65) (Span.holds cert66)) (Holds.concat (Span.holds cert67) (Holds.concat (Span.holds cert68) (Span.holds cert69))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert70) (Span.holds cert71)) (Holds.concat (Span.holds cert72) (Holds.concat (Span.holds cert73) (Span.holds cert74)))) (Holds.concat (Holds.concat (Span.holds cert75) (Span.holds cert76)) (Holds.concat (Span.holds cert77) (Holds.concat (Span.holds cert78) (Span.holds cert79))))))))

end Sic4.Anchor.Replay.Linear
