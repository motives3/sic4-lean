import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 12290 12330 := by decide +kernel
private theorem cert1 : Span test 12330 12368 := by decide +kernel
private theorem cert2 : Span test 12368 12402 := by decide +kernel
private theorem cert3 : Span test 12402 12421 := by decide +kernel
private theorem cert4 : Span test 12421 12436 := by decide +kernel
private theorem cert5 : Span test 12436 12455 := by decide +kernel
private theorem cert6 : Span test 12455 12483 := by decide +kernel
private theorem cert7 : Span test 12483 12505 := by decide +kernel
private theorem cert8 : Span test 12505 12527 := by decide +kernel
private theorem cert9 : Span test 12527 12547 := by decide +kernel
private theorem cert10 : Span test 12547 12568 := by decide +kernel
private theorem cert11 : Span test 12568 12594 := by decide +kernel
private theorem cert12 : Span test 12594 12617 := by decide +kernel
private theorem cert13 : Span test 12617 12639 := by decide +kernel
private theorem cert14 : Span test 12639 12662 := by decide +kernel
private theorem cert15 : Span test 12662 12688 := by decide +kernel
private theorem cert16 : Span test 12688 12702 := by decide +kernel
private theorem cert17 : Span test 12702 12722 := by decide +kernel
private theorem cert18 : Span test 12722 12743 := by decide +kernel
private theorem cert19 : Span test 12743 12762 := by decide +kernel
private theorem cert20 : Span test 12762 12786 := by decide +kernel
private theorem cert21 : Span test 12786 12809 := by decide +kernel
private theorem cert22 : Span test 12809 12838 := by decide +kernel
private theorem cert23 : Span test 12838 12865 := by decide +kernel
private theorem cert24 : Span test 12865 12887 := by decide +kernel
private theorem cert25 : Span test 12887 12908 := by decide +kernel
private theorem cert26 : Span test 12908 12930 := by decide +kernel
private theorem cert27 : Span test 12930 12956 := by decide +kernel
private theorem cert28 : Span test 12956 12982 := by decide +kernel
private theorem cert29 : Span test 12982 13007 := by decide +kernel
private theorem cert30 : Span test 13007 13029 := by decide +kernel
private theorem cert31 : Span test 13029 13047 := by decide +kernel
private theorem cert32 : Span test 13047 13068 := by decide +kernel
private theorem cert33 : Span test 13068 13085 := by decide +kernel
private theorem cert34 : Span test 13085 13101 := by decide +kernel
private theorem cert35 : Span test 13101 13117 := by decide +kernel
private theorem cert36 : Span test 13117 13132 := by decide +kernel
private theorem cert37 : Span test 13132 13152 := by decide +kernel
private theorem cert38 : Span test 13152 13169 := by decide +kernel
private theorem cert39 : Span test 13169 13191 := by decide +kernel
private theorem cert40 : Span test 13191 13214 := by decide +kernel
private theorem cert41 : Span test 13214 13235 := by decide +kernel
private theorem cert42 : Span test 13235 13259 := by decide +kernel
private theorem cert43 : Span test 13259 13276 := by decide +kernel
private theorem cert44 : Span test 13276 13302 := by decide +kernel
private theorem cert45 : Span test 13302 13329 := by decide +kernel
private theorem cert46 : Span test 13329 13346 := by decide +kernel
private theorem cert47 : Span test 13346 13379 := by decide +kernel
private theorem cert48 : Span test 13379 13406 := by decide +kernel
private theorem cert49 : Span test 13406 13424 := by decide +kernel
private theorem cert50 : Span test 13424 13448 := by decide +kernel
private theorem cert51 : Span test 13448 13473 := by decide +kernel
private theorem cert52 : Span test 13473 13497 := by decide +kernel
private theorem cert53 : Span test 13497 13521 := by decide +kernel
private theorem cert54 : Span test 13521 13537 := by decide +kernel
private theorem cert55 : Span test 13537 13553 := by decide +kernel
private theorem cert56 : Span test 13553 13571 := by decide +kernel
private theorem cert57 : Span test 13571 13586 := by decide +kernel
private theorem cert58 : Span test 13586 13590 := by decide +kernel

theorem Pass12 : Holds test 12290 13590 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Holds.concat (Span.holds cert3) (Span.holds cert4)) (Holds.concat (Span.holds cert5) (Span.holds cert6)))) (Holds.concat (Holds.concat (Span.holds cert7) (Holds.concat (Span.holds cert8) (Span.holds cert9))) (Holds.concat (Holds.concat (Span.holds cert10) (Span.holds cert11)) (Holds.concat (Span.holds cert12) (Span.holds cert13))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert14) (Holds.concat (Span.holds cert15) (Span.holds cert16))) (Holds.concat (Holds.concat (Span.holds cert17) (Span.holds cert18)) (Holds.concat (Span.holds cert19) (Span.holds cert20)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert21) (Span.holds cert22)) (Holds.concat (Span.holds cert23) (Span.holds cert24))) (Holds.concat (Holds.concat (Span.holds cert25) (Span.holds cert26)) (Holds.concat (Span.holds cert27) (Span.holds cert28)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert29) (Holds.concat (Span.holds cert30) (Span.holds cert31))) (Holds.concat (Holds.concat (Span.holds cert32) (Span.holds cert33)) (Holds.concat (Span.holds cert34) (Span.holds cert35)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert36) (Span.holds cert37)) (Holds.concat (Span.holds cert38) (Span.holds cert39))) (Holds.concat (Holds.concat (Span.holds cert40) (Span.holds cert41)) (Holds.concat (Span.holds cert42) (Span.holds cert43))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert44) (Holds.concat (Span.holds cert45) (Span.holds cert46))) (Holds.concat (Holds.concat (Span.holds cert47) (Span.holds cert48)) (Holds.concat (Span.holds cert49) (Span.holds cert50)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert51) (Span.holds cert52)) (Holds.concat (Span.holds cert53) (Span.holds cert54))) (Holds.concat (Holds.concat (Span.holds cert55) (Span.holds cert56)) (Holds.concat (Span.holds cert57) (Span.holds cert58)))))))

end Sic4.Anchor.Replay.Linear
