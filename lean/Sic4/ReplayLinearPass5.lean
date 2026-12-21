import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 10000 10025 := by decide +kernel
private theorem cert1 : Span test 10025 10049 := by decide +kernel
private theorem cert2 : Span test 10049 10071 := by decide +kernel
private theorem cert3 : Span test 10071 10097 := by decide +kernel
private theorem cert4 : Span test 10097 10122 := by decide +kernel
private theorem cert5 : Span test 10122 10146 := by decide +kernel
private theorem cert6 : Span test 10146 10166 := by decide +kernel
private theorem cert7 : Span test 10166 10186 := by decide +kernel
private theorem cert8 : Span test 10186 10206 := by decide +kernel
private theorem cert9 : Span test 10206 10226 := by decide +kernel
private theorem cert10 : Span test 10226 10243 := by decide +kernel
private theorem cert11 : Span test 10243 10260 := by decide +kernel
private theorem cert12 : Span test 10260 10280 := by decide +kernel
private theorem cert13 : Span test 10280 10296 := by decide +kernel
private theorem cert14 : Span test 10296 10319 := by decide +kernel
private theorem cert15 : Span test 10319 10343 := by decide +kernel
private theorem cert16 : Span test 10343 10364 := by decide +kernel
private theorem cert17 : Span test 10364 10381 := by decide +kernel
private theorem cert18 : Span test 10381 10397 := by decide +kernel
private theorem cert19 : Span test 10397 10416 := by decide +kernel
private theorem cert20 : Span test 10416 10437 := by decide +kernel

theorem Pass5 : Holds test 10000 10437 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Holds.concat (Span.holds cert3) (Span.holds cert4)))) (Holds.concat (Holds.concat (Span.holds cert5) (Span.holds cert6)) (Holds.concat (Span.holds cert7) (Holds.concat (Span.holds cert8) (Span.holds cert9))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert10) (Span.holds cert11)) (Holds.concat (Span.holds cert12) (Holds.concat (Span.holds cert13) (Span.holds cert14)))) (Holds.concat (Holds.concat (Span.holds cert15) (Holds.concat (Span.holds cert16) (Span.holds cert17))) (Holds.concat (Span.holds cert18) (Holds.concat (Span.holds cert19) (Span.holds cert20))))))

end Sic4.Anchor.Replay.Linear
