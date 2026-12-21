import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6726 : Holds checkMinor 6726 6728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6728 : Holds checkMinor 6728 6730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6730 : Holds checkMinor 6730 6732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6732 : Holds checkMinor 6732 6734 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6734 : Holds checkMinor 6734 6736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6736 : Holds checkMinor 6736 6738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6738 : Holds checkMinor 6738 6740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6740 : Holds checkMinor 6740 6742 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6742 : Holds checkMinor 6742 6744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6744 : Holds checkMinor 6744 6746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6746 : Holds checkMinor 6746 6748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6748 : Holds checkMinor 6748 6750 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6750 : Holds checkMinor 6750 6752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6752 : Holds checkMinor 6752 6754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6754 : Holds checkMinor 6754 6756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6756 : Holds checkMinor 6756 6758 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6726 : Holds checkMinor 6726 6758 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6726 sectionMinor6728) (Holds.concat sectionMinor6730 sectionMinor6732)) (Holds.concat (Holds.concat sectionMinor6734 sectionMinor6736) (Holds.concat sectionMinor6738 sectionMinor6740))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6742 sectionMinor6744) (Holds.concat sectionMinor6746 sectionMinor6748)) (Holds.concat (Holds.concat sectionMinor6750 sectionMinor6752) (Holds.concat sectionMinor6754 sectionMinor6756))))

end Sic4.Anchor.Replay.Roots
