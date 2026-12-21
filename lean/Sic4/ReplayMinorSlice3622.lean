import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3622 : Holds checkMinor 3622 3624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3624 : Holds checkMinor 3624 3626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3626 : Holds checkMinor 3626 3628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3628 : Holds checkMinor 3628 3630 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3630 : Holds checkMinor 3630 3632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3632 : Holds checkMinor 3632 3634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3634 : Holds checkMinor 3634 3636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3636 : Holds checkMinor 3636 3638 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3638 : Holds checkMinor 3638 3640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3640 : Holds checkMinor 3640 3642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3642 : Holds checkMinor 3642 3644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3644 : Holds checkMinor 3644 3646 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3646 : Holds checkMinor 3646 3648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3648 : Holds checkMinor 3648 3650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3650 : Holds checkMinor 3650 3652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3652 : Holds checkMinor 3652 3654 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3622 : Holds checkMinor 3622 3654 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3622 sectionMinor3624) (Holds.concat sectionMinor3626 sectionMinor3628)) (Holds.concat (Holds.concat sectionMinor3630 sectionMinor3632) (Holds.concat sectionMinor3634 sectionMinor3636))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3638 sectionMinor3640) (Holds.concat sectionMinor3642 sectionMinor3644)) (Holds.concat (Holds.concat sectionMinor3646 sectionMinor3648) (Holds.concat sectionMinor3650 sectionMinor3652))))

end Sic4.Anchor.Replay.Roots
