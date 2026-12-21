import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 10437 10454 := by decide +kernel
private theorem cert1 : Span test 10454 10470 := by decide +kernel
private theorem cert2 : Span test 10470 10480 := by decide +kernel
private theorem cert3 : Span test 10480 10502 := by decide +kernel
private theorem cert4 : Span test 10502 10517 := by decide +kernel
private theorem cert5 : Span test 10517 10530 := by decide +kernel
private theorem cert6 : Span test 10530 10539 := by decide +kernel
private theorem cert7 : Span test 10539 10547 := by decide +kernel
private theorem cert8 : Span test 10547 10559 := by decide +kernel
private theorem cert9 : Span test 10559 10578 := by decide +kernel
private theorem cert10 : Span test 10578 10592 := by decide +kernel
private theorem cert11 : Span test 10592 10598 := by decide +kernel
private theorem cert12 : Span test 10598 10605 := by decide +kernel
private theorem cert13 : Span test 10605 10613 := by decide +kernel
private theorem cert14 : Span test 10613 10614 := by decide +kernel

theorem Pass6 : Holds test 10437 10614 :=
  (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Holds.concat (Span.holds cert3) (Span.holds cert4)) (Holds.concat (Span.holds cert5) (Span.holds cert6)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert7) (Span.holds cert8)) (Holds.concat (Span.holds cert9) (Span.holds cert10))) (Holds.concat (Holds.concat (Span.holds cert11) (Span.holds cert12)) (Holds.concat (Span.holds cert13) (Span.holds cert14)))))

end Sic4.Anchor.Replay.Linear
