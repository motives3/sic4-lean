import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4646 : Holds checkMinor 4646 4648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4648 : Holds checkMinor 4648 4650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4650 : Holds checkMinor 4650 4652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4652 : Holds checkMinor 4652 4654 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4654 : Holds checkMinor 4654 4656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4656 : Holds checkMinor 4656 4658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4658 : Holds checkMinor 4658 4660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4660 : Holds checkMinor 4660 4662 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4662 : Holds checkMinor 4662 4664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4664 : Holds checkMinor 4664 4666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4666 : Holds checkMinor 4666 4668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4668 : Holds checkMinor 4668 4670 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4670 : Holds checkMinor 4670 4672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4672 : Holds checkMinor 4672 4674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4674 : Holds checkMinor 4674 4676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4676 : Holds checkMinor 4676 4678 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4646 : Holds checkMinor 4646 4678 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4646 sectionMinor4648) (Holds.concat sectionMinor4650 sectionMinor4652)) (Holds.concat (Holds.concat sectionMinor4654 sectionMinor4656) (Holds.concat sectionMinor4658 sectionMinor4660))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4662 sectionMinor4664) (Holds.concat sectionMinor4666 sectionMinor4668)) (Holds.concat (Holds.concat sectionMinor4670 sectionMinor4672) (Holds.concat sectionMinor4674 sectionMinor4676))))

end Sic4.Anchor.Replay.Roots
