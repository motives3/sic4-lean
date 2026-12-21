import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 11845 11853 := by decide +kernel
private theorem cert1 : Span test 11853 11860 := by decide +kernel
private theorem cert2 : Span test 11860 11866 := by decide +kernel
private theorem cert3 : Span test 11866 11873 := by decide +kernel
private theorem cert4 : Span test 11873 11889 := by decide +kernel
private theorem cert5 : Span test 11889 11939 := by decide +kernel
private theorem cert6 : Span test 11939 11976 := by decide +kernel
private theorem cert7 : Span test 11976 12023 := by decide +kernel
private theorem cert8 : Span test 12023 12061 := by decide +kernel
private theorem cert9 : Span test 12061 12088 := by decide +kernel
private theorem cert10 : Span test 12088 12127 := by decide +kernel
private theorem cert11 : Span test 12127 12154 := by decide +kernel
private theorem cert12 : Span test 12154 12186 := by decide +kernel
private theorem cert13 : Span test 12186 12229 := by decide +kernel
private theorem cert14 : Span test 12229 12265 := by decide +kernel
private theorem cert15 : Span test 12265 12290 := by decide +kernel

theorem Pass11 : Holds test 11845 12290 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Span.holds cert3))) (Holds.concat (Holds.concat (Span.holds cert4) (Span.holds cert5)) (Holds.concat (Span.holds cert6) (Span.holds cert7)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert8) (Span.holds cert9)) (Holds.concat (Span.holds cert10) (Span.holds cert11))) (Holds.concat (Holds.concat (Span.holds cert12) (Span.holds cert13)) (Holds.concat (Span.holds cert14) (Span.holds cert15)))))

end Sic4.Anchor.Replay.Linear
