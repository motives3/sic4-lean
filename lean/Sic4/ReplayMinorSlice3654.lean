import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3654 : Holds checkMinor 3654 3656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3656 : Holds checkMinor 3656 3658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3658 : Holds checkMinor 3658 3660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3660 : Holds checkMinor 3660 3662 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3662 : Holds checkMinor 3662 3664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3664 : Holds checkMinor 3664 3666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3666 : Holds checkMinor 3666 3668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3668 : Holds checkMinor 3668 3670 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3670 : Holds checkMinor 3670 3672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3672 : Holds checkMinor 3672 3674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3674 : Holds checkMinor 3674 3676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3676 : Holds checkMinor 3676 3678 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3678 : Holds checkMinor 3678 3680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3680 : Holds checkMinor 3680 3682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3682 : Holds checkMinor 3682 3684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3684 : Holds checkMinor 3684 3686 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3654 : Holds checkMinor 3654 3686 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3654 sectionMinor3656) (Holds.concat sectionMinor3658 sectionMinor3660)) (Holds.concat (Holds.concat sectionMinor3662 sectionMinor3664) (Holds.concat sectionMinor3666 sectionMinor3668))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3670 sectionMinor3672) (Holds.concat sectionMinor3674 sectionMinor3676)) (Holds.concat (Holds.concat sectionMinor3678 sectionMinor3680) (Holds.concat sectionMinor3682 sectionMinor3684))))

end Sic4.Anchor.Replay.Roots
