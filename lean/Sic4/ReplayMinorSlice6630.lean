import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6630 : Holds checkMinor 6630 6632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6632 : Holds checkMinor 6632 6634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6634 : Holds checkMinor 6634 6636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6636 : Holds checkMinor 6636 6638 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6638 : Holds checkMinor 6638 6640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6640 : Holds checkMinor 6640 6642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6642 : Holds checkMinor 6642 6644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6644 : Holds checkMinor 6644 6646 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6646 : Holds checkMinor 6646 6648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6648 : Holds checkMinor 6648 6650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6650 : Holds checkMinor 6650 6652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6652 : Holds checkMinor 6652 6654 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6654 : Holds checkMinor 6654 6656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6656 : Holds checkMinor 6656 6658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6658 : Holds checkMinor 6658 6660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6660 : Holds checkMinor 6660 6662 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6630 : Holds checkMinor 6630 6662 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6630 sectionMinor6632) (Holds.concat sectionMinor6634 sectionMinor6636)) (Holds.concat (Holds.concat sectionMinor6638 sectionMinor6640) (Holds.concat sectionMinor6642 sectionMinor6644))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6646 sectionMinor6648) (Holds.concat sectionMinor6650 sectionMinor6652)) (Holds.concat (Holds.concat sectionMinor6654 sectionMinor6656) (Holds.concat sectionMinor6658 sectionMinor6660))))

end Sic4.Anchor.Replay.Roots
