import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3718 : Holds checkMinor 3718 3720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3720 : Holds checkMinor 3720 3722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3722 : Holds checkMinor 3722 3724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3724 : Holds checkMinor 3724 3726 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3726 : Holds checkMinor 3726 3728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3728 : Holds checkMinor 3728 3730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3730 : Holds checkMinor 3730 3732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3732 : Holds checkMinor 3732 3734 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3734 : Holds checkMinor 3734 3736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3736 : Holds checkMinor 3736 3738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3738 : Holds checkMinor 3738 3740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3740 : Holds checkMinor 3740 3742 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3742 : Holds checkMinor 3742 3744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3744 : Holds checkMinor 3744 3746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3746 : Holds checkMinor 3746 3748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3748 : Holds checkMinor 3748 3750 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3718 : Holds checkMinor 3718 3750 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3718 sectionMinor3720) (Holds.concat sectionMinor3722 sectionMinor3724)) (Holds.concat (Holds.concat sectionMinor3726 sectionMinor3728) (Holds.concat sectionMinor3730 sectionMinor3732))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3734 sectionMinor3736) (Holds.concat sectionMinor3738 sectionMinor3740)) (Holds.concat (Holds.concat sectionMinor3742 sectionMinor3744) (Holds.concat sectionMinor3746 sectionMinor3748))))

end Sic4.Anchor.Replay.Roots
