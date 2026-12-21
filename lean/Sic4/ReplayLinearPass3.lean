import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 8194 8254 := by decide +kernel
private theorem cert1 : Span test 8254 8307 := by decide +kernel
private theorem cert2 : Span test 8307 8349 := by decide +kernel
private theorem cert3 : Span test 8349 8385 := by decide +kernel
private theorem cert4 : Span test 8385 8419 := by decide +kernel
private theorem cert5 : Span test 8419 8465 := by decide +kernel
private theorem cert6 : Span test 8465 8499 := by decide +kernel
private theorem cert7 : Span test 8499 8528 := by decide +kernel
private theorem cert8 : Span test 8528 8552 := by decide +kernel
private theorem cert9 : Span test 8552 8574 := by decide +kernel
private theorem cert10 : Span test 8574 8596 := by decide +kernel
private theorem cert11 : Span test 8596 8614 := by decide +kernel
private theorem cert12 : Span test 8614 8633 := by decide +kernel
private theorem cert13 : Span test 8633 8648 := by decide +kernel
private theorem cert14 : Span test 8648 8660 := by decide +kernel
private theorem cert15 : Span test 8660 8674 := by decide +kernel
private theorem cert16 : Span test 8674 8683 := by decide +kernel
private theorem cert17 : Span test 8683 8696 := by decide +kernel
private theorem cert18 : Span test 8696 8707 := by decide +kernel
private theorem cert19 : Span test 8707 8718 := by decide +kernel
private theorem cert20 : Span test 8718 8740 := by decide +kernel
private theorem cert21 : Span test 8740 8770 := by decide +kernel
private theorem cert22 : Span test 8770 8799 := by decide +kernel
private theorem cert23 : Span test 8799 8820 := by decide +kernel
private theorem cert24 : Span test 8820 8842 := by decide +kernel
private theorem cert25 : Span test 8842 8863 := by decide +kernel
private theorem cert26 : Span test 8863 8883 := by decide +kernel
private theorem cert27 : Span test 8883 8900 := by decide +kernel
private theorem cert28 : Span test 8900 8914 := by decide +kernel
private theorem cert29 : Span test 8914 8933 := by decide +kernel
private theorem cert30 : Span test 8933 8948 := by decide +kernel
private theorem cert31 : Span test 8948 8964 := by decide +kernel
private theorem cert32 : Span test 8964 8980 := by decide +kernel
private theorem cert33 : Span test 8980 8995 := by decide +kernel
private theorem cert34 : Span test 8995 9008 := by decide +kernel
private theorem cert35 : Span test 9008 9022 := by decide +kernel
private theorem cert36 : Span test 9022 9037 := by decide +kernel
private theorem cert37 : Span test 9037 9052 := by decide +kernel
private theorem cert38 : Span test 9052 9064 := by decide +kernel
private theorem cert39 : Span test 9064 9076 := by decide +kernel
private theorem cert40 : Span test 9076 9090 := by decide +kernel
private theorem cert41 : Span test 9090 9099 := by decide +kernel
private theorem cert42 : Span test 9099 9107 := by decide +kernel
private theorem cert43 : Span test 9107 9118 := by decide +kernel
private theorem cert44 : Span test 9118 9125 := by decide +kernel
private theorem cert45 : Span test 9125 9131 := by decide +kernel
private theorem cert46 : Span test 9131 9139 := by decide +kernel
private theorem cert47 : Span test 9139 9146 := by decide +kernel
private theorem cert48 : Span test 9146 9152 := by decide +kernel
private theorem cert49 : Span test 9152 9155 := by decide +kernel
private theorem cert50 : Span test 9155 9162 := by decide +kernel
private theorem cert51 : Span test 9162 9168 := by decide +kernel
private theorem cert52 : Span test 9168 9174 := by decide +kernel
private theorem cert53 : Span test 9174 9181 := by decide +kernel
private theorem cert54 : Span test 9181 9188 := by decide +kernel
private theorem cert55 : Span test 9188 9195 := by decide +kernel
private theorem cert56 : Span test 9195 9203 := by decide +kernel
private theorem cert57 : Span test 9203 9207 := by decide +kernel
private theorem cert58 : Span test 9207 9218 := by decide +kernel
private theorem cert59 : Span test 9218 9243 := by decide +kernel
private theorem cert60 : Span test 9243 9258 := by decide +kernel
private theorem cert61 : Span test 9258 9275 := by decide +kernel
private theorem cert62 : Span test 9275 9290 := by decide +kernel

theorem Pass3 : Holds test 8194 9290 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Holds.concat (Span.holds cert3) (Span.holds cert4)) (Holds.concat (Span.holds cert5) (Span.holds cert6)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert7) (Span.holds cert8)) (Holds.concat (Span.holds cert9) (Span.holds cert10))) (Holds.concat (Holds.concat (Span.holds cert11) (Span.holds cert12)) (Holds.concat (Span.holds cert13) (Span.holds cert14))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert15) (Span.holds cert16)) (Holds.concat (Span.holds cert17) (Span.holds cert18))) (Holds.concat (Holds.concat (Span.holds cert19) (Span.holds cert20)) (Holds.concat (Span.holds cert21) (Span.holds cert22)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert23) (Span.holds cert24)) (Holds.concat (Span.holds cert25) (Span.holds cert26))) (Holds.concat (Holds.concat (Span.holds cert27) (Span.holds cert28)) (Holds.concat (Span.holds cert29) (Span.holds cert30)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert31) (Span.holds cert32)) (Holds.concat (Span.holds cert33) (Span.holds cert34))) (Holds.concat (Holds.concat (Span.holds cert35) (Span.holds cert36)) (Holds.concat (Span.holds cert37) (Span.holds cert38)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert39) (Span.holds cert40)) (Holds.concat (Span.holds cert41) (Span.holds cert42))) (Holds.concat (Holds.concat (Span.holds cert43) (Span.holds cert44)) (Holds.concat (Span.holds cert45) (Span.holds cert46))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert47) (Span.holds cert48)) (Holds.concat (Span.holds cert49) (Span.holds cert50))) (Holds.concat (Holds.concat (Span.holds cert51) (Span.holds cert52)) (Holds.concat (Span.holds cert53) (Span.holds cert54)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert55) (Span.holds cert56)) (Holds.concat (Span.holds cert57) (Span.holds cert58))) (Holds.concat (Holds.concat (Span.holds cert59) (Span.holds cert60)) (Holds.concat (Span.holds cert61) (Span.holds cert62)))))))

end Sic4.Anchor.Replay.Linear
