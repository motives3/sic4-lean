import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7558 : Holds checkMinor 7558 7560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7560 : Holds checkMinor 7560 7562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7562 : Holds checkMinor 7562 7564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7564 : Holds checkMinor 7564 7566 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7566 : Holds checkMinor 7566 7568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7568 : Holds checkMinor 7568 7570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7570 : Holds checkMinor 7570 7572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7572 : Holds checkMinor 7572 7574 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7574 : Holds checkMinor 7574 7576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7576 : Holds checkMinor 7576 7578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7578 : Holds checkMinor 7578 7580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7580 : Holds checkMinor 7580 7582 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7582 : Holds checkMinor 7582 7584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7584 : Holds checkMinor 7584 7586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7586 : Holds checkMinor 7586 7588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7588 : Holds checkMinor 7588 7590 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7558 : Holds checkMinor 7558 7590 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7558 sectionMinor7560) (Holds.concat sectionMinor7562 sectionMinor7564)) (Holds.concat (Holds.concat sectionMinor7566 sectionMinor7568) (Holds.concat sectionMinor7570 sectionMinor7572))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7574 sectionMinor7576) (Holds.concat sectionMinor7578 sectionMinor7580)) (Holds.concat (Holds.concat sectionMinor7582 sectionMinor7584) (Holds.concat sectionMinor7586 sectionMinor7588))))

end Sic4.Anchor.Replay.Roots
