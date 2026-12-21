import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 9290 9302 := by decide +kernel
private theorem cert1 : Span test 9302 9310 := by decide +kernel
private theorem cert2 : Span test 9310 9319 := by decide +kernel
private theorem cert3 : Span test 9319 9328 := by decide +kernel
private theorem cert4 : Span test 9328 9334 := by decide +kernel
private theorem cert5 : Span test 9334 9342 := by decide +kernel
private theorem cert6 : Span test 9342 9349 := by decide +kernel
private theorem cert7 : Span test 9349 9355 := by decide +kernel
private theorem cert8 : Span test 9355 9360 := by decide +kernel
private theorem cert9 : Span test 9360 9367 := by decide +kernel
private theorem cert10 : Span test 9367 9373 := by decide +kernel
private theorem cert11 : Span test 9373 9379 := by decide +kernel
private theorem cert12 : Span test 9379 9386 := by decide +kernel
private theorem cert13 : Span test 9386 9393 := by decide +kernel
private theorem cert14 : Span test 9393 9399 := by decide +kernel
private theorem cert15 : Span test 9399 9449 := by decide +kernel
private theorem cert16 : Span test 9449 9482 := by decide +kernel
private theorem cert17 : Span test 9482 9505 := by decide +kernel
private theorem cert18 : Span test 9505 9525 := by decide +kernel
private theorem cert19 : Span test 9525 9540 := by decide +kernel
private theorem cert20 : Span test 9540 9556 := by decide +kernel
private theorem cert21 : Span test 9556 9569 := by decide +kernel
private theorem cert22 : Span test 9569 9581 := by decide +kernel
private theorem cert23 : Span test 9581 9595 := by decide +kernel
private theorem cert24 : Span test 9595 9606 := by decide +kernel
private theorem cert25 : Span test 9606 9618 := by decide +kernel
private theorem cert26 : Span test 9618 9629 := by decide +kernel
private theorem cert27 : Span test 9629 9641 := by decide +kernel
private theorem cert28 : Span test 9641 9651 := by decide +kernel
private theorem cert29 : Span test 9651 9662 := by decide +kernel
private theorem cert30 : Span test 9662 9669 := by decide +kernel
private theorem cert31 : Span test 9669 9681 := by decide +kernel
private theorem cert32 : Span test 9681 9692 := by decide +kernel
private theorem cert33 : Span test 9692 9699 := by decide +kernel
private theorem cert34 : Span test 9699 9704 := by decide +kernel
private theorem cert35 : Span test 9704 9709 := by decide +kernel
private theorem cert36 : Span test 9709 9717 := by decide +kernel
private theorem cert37 : Span test 9717 9723 := by decide +kernel
private theorem cert38 : Span test 9723 9732 := by decide +kernel
private theorem cert39 : Span test 9732 9747 := by decide +kernel
private theorem cert40 : Span test 9747 9792 := by decide +kernel
private theorem cert41 : Span test 9792 9833 := by decide +kernel
private theorem cert42 : Span test 9833 9872 := by decide +kernel
private theorem cert43 : Span test 9872 9910 := by decide +kernel
private theorem cert44 : Span test 9910 9944 := by decide +kernel
private theorem cert45 : Span test 9944 9974 := by decide +kernel
private theorem cert46 : Span test 9974 10000 := by decide +kernel

theorem Pass4 : Holds test 9290 10000 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Holds.concat (Span.holds cert3) (Span.holds cert4)))) (Holds.concat (Holds.concat (Span.holds cert5) (Holds.concat (Span.holds cert6) (Span.holds cert7))) (Holds.concat (Span.holds cert8) (Holds.concat (Span.holds cert9) (Span.holds cert10))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert11) (Holds.concat (Span.holds cert12) (Span.holds cert13))) (Holds.concat (Span.holds cert14) (Holds.concat (Span.holds cert15) (Span.holds cert16)))) (Holds.concat (Holds.concat (Span.holds cert17) (Holds.concat (Span.holds cert18) (Span.holds cert19))) (Holds.concat (Span.holds cert20) (Holds.concat (Span.holds cert21) (Span.holds cert22)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert23) (Holds.concat (Span.holds cert24) (Span.holds cert25))) (Holds.concat (Span.holds cert26) (Holds.concat (Span.holds cert27) (Span.holds cert28)))) (Holds.concat (Holds.concat (Span.holds cert29) (Holds.concat (Span.holds cert30) (Span.holds cert31))) (Holds.concat (Span.holds cert32) (Holds.concat (Span.holds cert33) (Span.holds cert34))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert35) (Holds.concat (Span.holds cert36) (Span.holds cert37))) (Holds.concat (Span.holds cert38) (Holds.concat (Span.holds cert39) (Span.holds cert40)))) (Holds.concat (Holds.concat (Span.holds cert41) (Holds.concat (Span.holds cert42) (Span.holds cert43))) (Holds.concat (Span.holds cert44) (Holds.concat (Span.holds cert45) (Span.holds cert46)))))))

end Sic4.Anchor.Replay.Linear
