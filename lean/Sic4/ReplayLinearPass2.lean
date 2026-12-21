import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 4200 4240 := by decide +kernel
private theorem cert1 : Span test 4240 4280 := by decide +kernel
private theorem cert2 : Span test 4280 4315 := by decide +kernel
private theorem cert3 : Span test 4315 4350 := by decide +kernel
private theorem cert4 : Span test 4350 4384 := by decide +kernel
private theorem cert5 : Span test 4384 4423 := by decide +kernel
private theorem cert6 : Span test 4423 4455 := by decide +kernel
private theorem cert7 : Span test 4455 4487 := by decide +kernel
private theorem cert8 : Span test 4487 4519 := by decide +kernel
private theorem cert9 : Span test 4519 4546 := by decide +kernel
private theorem cert10 : Span test 4546 4575 := by decide +kernel
private theorem cert11 : Span test 4575 4605 := by decide +kernel
private theorem cert12 : Span test 4605 4635 := by decide +kernel
private theorem cert13 : Span test 4635 4660 := by decide +kernel
private theorem cert14 : Span test 4660 4684 := by decide +kernel
private theorem cert15 : Span test 4684 4708 := by decide +kernel
private theorem cert16 : Span test 4708 4785 := by decide +kernel
private theorem cert17 : Span test 4785 4858 := by decide +kernel
private theorem cert18 : Span test 4858 4927 := by decide +kernel
private theorem cert19 : Span test 4927 4993 := by decide +kernel
private theorem cert20 : Span test 4993 5057 := by decide +kernel
private theorem cert21 : Span test 5057 5120 := by decide +kernel
private theorem cert22 : Span test 5120 5181 := by decide +kernel
private theorem cert23 : Span test 5181 5241 := by decide +kernel
private theorem cert24 : Span test 5241 5300 := by decide +kernel
private theorem cert25 : Span test 5300 5358 := by decide +kernel
private theorem cert26 : Span test 5358 5415 := by decide +kernel
private theorem cert27 : Span test 5415 5470 := by decide +kernel
private theorem cert28 : Span test 5470 5525 := by decide +kernel
private theorem cert29 : Span test 5525 5579 := by decide +kernel
private theorem cert30 : Span test 5579 5632 := by decide +kernel
private theorem cert31 : Span test 5632 5685 := by decide +kernel
private theorem cert32 : Span test 5685 5736 := by decide +kernel
private theorem cert33 : Span test 5736 5787 := by decide +kernel
private theorem cert34 : Span test 5787 5837 := by decide +kernel
private theorem cert35 : Span test 5837 5886 := by decide +kernel
private theorem cert36 : Span test 5886 5932 := by decide +kernel
private theorem cert37 : Span test 5932 5979 := by decide +kernel
private theorem cert38 : Span test 5979 6026 := by decide +kernel
private theorem cert39 : Span test 6026 6073 := by decide +kernel
private theorem cert40 : Span test 6073 6117 := by decide +kernel
private theorem cert41 : Span test 6117 6158 := by decide +kernel
private theorem cert42 : Span test 6158 6197 := by decide +kernel
private theorem cert43 : Span test 6197 6236 := by decide +kernel
private theorem cert44 : Span test 6236 6269 := by decide +kernel
private theorem cert45 : Span test 6269 6301 := by decide +kernel
private theorem cert46 : Span test 6301 6332 := by decide +kernel
private theorem cert47 : Span test 6332 6360 := by decide +kernel
private theorem cert48 : Span test 6360 6438 := by decide +kernel
private theorem cert49 : Span test 6438 6534 := by decide +kernel
private theorem cert50 : Span test 6534 6630 := by decide +kernel
private theorem cert51 : Span test 6630 6726 := by decide +kernel
private theorem cert52 : Span test 6726 6822 := by decide +kernel
private theorem cert53 : Span test 6822 6918 := by decide +kernel
private theorem cert54 : Span test 6918 7014 := by decide +kernel
private theorem cert55 : Span test 7014 7110 := by decide +kernel
private theorem cert56 : Span test 7110 7206 := by decide +kernel
private theorem cert57 : Span test 7206 7302 := by decide +kernel
private theorem cert58 : Span test 7302 7398 := by decide +kernel
private theorem cert59 : Span test 7398 7494 := by decide +kernel
private theorem cert60 : Span test 7494 7590 := by decide +kernel
private theorem cert61 : Span test 7590 7686 := by decide +kernel
private theorem cert62 : Span test 7686 7782 := by decide +kernel
private theorem cert63 : Span test 7782 7878 := by decide +kernel
private theorem cert64 : Span test 7878 7974 := by decide +kernel
private theorem cert65 : Span test 7974 8070 := by decide +kernel
private theorem cert66 : Span test 8070 8166 := by decide +kernel
private theorem cert67 : Span test 8166 8194 := by decide +kernel

theorem Pass2 : Holds test 4200 8194 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Span.holds cert3))) (Holds.concat (Holds.concat (Span.holds cert4) (Span.holds cert5)) (Holds.concat (Span.holds cert6) (Span.holds cert7)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert8) (Span.holds cert9)) (Holds.concat (Span.holds cert10) (Span.holds cert11))) (Holds.concat (Holds.concat (Span.holds cert12) (Span.holds cert13)) (Holds.concat (Span.holds cert14) (Holds.concat (Span.holds cert15) (Span.holds cert16)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert17) (Span.holds cert18)) (Holds.concat (Span.holds cert19) (Span.holds cert20))) (Holds.concat (Holds.concat (Span.holds cert21) (Span.holds cert22)) (Holds.concat (Span.holds cert23) (Span.holds cert24)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert25) (Span.holds cert26)) (Holds.concat (Span.holds cert27) (Span.holds cert28))) (Holds.concat (Holds.concat (Span.holds cert29) (Span.holds cert30)) (Holds.concat (Span.holds cert31) (Holds.concat (Span.holds cert32) (Span.holds cert33))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert34) (Span.holds cert35)) (Holds.concat (Span.holds cert36) (Span.holds cert37))) (Holds.concat (Holds.concat (Span.holds cert38) (Span.holds cert39)) (Holds.concat (Span.holds cert40) (Span.holds cert41)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert42) (Span.holds cert43)) (Holds.concat (Span.holds cert44) (Span.holds cert45))) (Holds.concat (Holds.concat (Span.holds cert46) (Span.holds cert47)) (Holds.concat (Span.holds cert48) (Holds.concat (Span.holds cert49) (Span.holds cert50)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert51) (Span.holds cert52)) (Holds.concat (Span.holds cert53) (Span.holds cert54))) (Holds.concat (Holds.concat (Span.holds cert55) (Span.holds cert56)) (Holds.concat (Span.holds cert57) (Span.holds cert58)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert59) (Span.holds cert60)) (Holds.concat (Span.holds cert61) (Span.holds cert62))) (Holds.concat (Holds.concat (Span.holds cert63) (Span.holds cert64)) (Holds.concat (Span.holds cert65) (Holds.concat (Span.holds cert66) (Span.holds cert67))))))))

end Sic4.Anchor.Replay.Linear
