import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 0 52 := by decide +kernel
private theorem cert1 : Span test 52 118 := by decide +kernel
private theorem cert2 : Span test 118 191 := by decide +kernel
private theorem cert3 : Span test 191 273 := by decide +kernel
private theorem cert4 : Span test 273 344 := by decide +kernel
private theorem cert5 : Span test 344 408 := by decide +kernel
private theorem cert6 : Span test 408 465 := by decide +kernel
private theorem cert7 : Span test 465 521 := by decide +kernel
private theorem cert8 : Span test 521 598 := by decide +kernel
private theorem cert9 : Span test 598 667 := by decide +kernel
private theorem cert10 : Span test 667 732 := by decide +kernel
private theorem cert11 : Span test 732 794 := by decide +kernel
private theorem cert12 : Span test 794 854 := by decide +kernel
private theorem cert13 : Span test 854 911 := by decide +kernel
private theorem cert14 : Span test 911 963 := by decide +kernel
private theorem cert15 : Span test 963 1009 := by decide +kernel
private theorem cert16 : Span test 1009 1051 := by decide +kernel
private theorem cert17 : Span test 1051 1091 := by decide +kernel
private theorem cert18 : Span test 1091 1126 := by decide +kernel
private theorem cert19 : Span test 1126 1161 := by decide +kernel
private theorem cert20 : Span test 1161 1192 := by decide +kernel
private theorem cert21 : Span test 1192 1221 := by decide +kernel
private theorem cert22 : Span test 1221 1240 := by decide +kernel
private theorem cert23 : Span test 1240 1254 := by decide +kernel
private theorem cert24 : Span test 1254 1312 := by decide +kernel
private theorem cert25 : Span test 1312 1372 := by decide +kernel
private theorem cert26 : Span test 1372 1426 := by decide +kernel
private theorem cert27 : Span test 1426 1475 := by decide +kernel
private theorem cert28 : Span test 1475 1521 := by decide +kernel
private theorem cert29 : Span test 1521 1563 := by decide +kernel
private theorem cert30 : Span test 1563 1606 := by decide +kernel
private theorem cert31 : Span test 1606 1646 := by decide +kernel
private theorem cert32 : Span test 1646 1683 := by decide +kernel
private theorem cert33 : Span test 1683 1700 := by decide +kernel

theorem Pass0 : Holds test 0 1700 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Span.holds cert3))) (Holds.concat (Holds.concat (Span.holds cert4) (Span.holds cert5)) (Holds.concat (Span.holds cert6) (Span.holds cert7)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert8) (Span.holds cert9)) (Holds.concat (Span.holds cert10) (Span.holds cert11))) (Holds.concat (Holds.concat (Span.holds cert12) (Span.holds cert13)) (Holds.concat (Span.holds cert14) (Holds.concat (Span.holds cert15) (Span.holds cert16)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert17) (Span.holds cert18)) (Holds.concat (Span.holds cert19) (Span.holds cert20))) (Holds.concat (Holds.concat (Span.holds cert21) (Span.holds cert22)) (Holds.concat (Span.holds cert23) (Span.holds cert24)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert25) (Span.holds cert26)) (Holds.concat (Span.holds cert27) (Span.holds cert28))) (Holds.concat (Holds.concat (Span.holds cert29) (Span.holds cert30)) (Holds.concat (Span.holds cert31) (Holds.concat (Span.holds cert32) (Span.holds cert33)))))))

end Sic4.Anchor.Replay.Linear
